#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use core::ops::{Deref, DerefMut, Index, IndexMut};

use libssz::{decode_vector, DecodeError, SszDecode, SszEncode};

use crate::error::TypeError;

/// A fixed-length SSZ vector with exactly `N` elements.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SszVector<T, const N: usize>(Vec<T>);

impl<T, const N: usize> SszVector<T, N> {
    /// Returns the fixed length `N`.
    pub fn len(&self) -> usize {
        N
    }

    /// Always returns `false` — a Vector always has `N` elements.
    pub fn is_empty(&self) -> bool {
        N == 0
    }

    /// Consume and return the inner `Vec<T>`.
    pub fn into_inner(self) -> Vec<T> {
        self.0
    }
}

impl<T, const N: usize> TryFrom<Vec<T>> for SszVector<T, N> {
    type Error = TypeError;

    fn try_from(vec: Vec<T>) -> Result<Self, Self::Error> {
        if vec.len() != N {
            return Err(TypeError::InvalidLength {
                expected: N,
                got: vec.len(),
            });
        }
        Ok(Self(vec))
    }
}

impl<T, const N: usize> Deref for SszVector<T, N> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.0
    }
}

/// Mutable access to the elements, but not to the length.
///
/// A `&mut [T]` cannot grow or shrink, so handing one out cannot break the
/// invariant that a `SszVector` holds exactly `N` elements. This is what lets a
/// consumer mutate an element in place (`vector[i] = x`, `iter_mut`, `get_mut`,
/// `sort`) instead of having to take the inner `Vec` apart and rebuild it, which
/// would be O(n) per mutation.
impl<T, const N: usize> DerefMut for SszVector<T, N> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.0
    }
}

impl<T, const N: usize, I: core::slice::SliceIndex<[T]>> Index<I> for SszVector<T, N> {
    type Output = I::Output;

    fn index(&self, index: I) -> &Self::Output {
        &self.0[index]
    }
}

impl<T, const N: usize, I: core::slice::SliceIndex<[T]>> IndexMut<I> for SszVector<T, N> {
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        &mut self.0[index]
    }
}

impl<T, const N: usize> IntoIterator for SszVector<T, N> {
    type Item = T;
    type IntoIter = alloc::vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, T, const N: usize> IntoIterator for &'a SszVector<T, N> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a, T, const N: usize> IntoIterator for &'a mut SszVector<T, N> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter_mut()
    }
}

// ── SSZ Encoding ──

impl<T: SszEncode, const N: usize> SszEncode for SszVector<T, N> {
    fn is_fixed_size() -> bool {
        T::is_fixed_size()
    }

    fn fixed_size() -> usize {
        if T::is_fixed_size() {
            T::fixed_size() * N
        } else {
            0
        }
    }

    fn encoded_len(&self) -> usize {
        self.0.encoded_len()
    }

    fn ssz_append(&self, buf: &mut Vec<u8>) {
        self.0.ssz_append(buf);
    }

    // `Vec<T>` builds the new `Vec<u8>`; for fixed-size items it delegates to the item
    // type.
    fn to_ssz(&self) -> Vec<u8> {
        self.0.to_ssz()
    }

    // The trait's default method, written out here unchanged. Aeneas does not translate an
    // implementation that uses the default: the default's loop takes the whole implementation
    // as an argument, and `impl_def` (Aeneas' macro for trait implementations) cannot unroll
    // it.
    fn ssz_append_fixed_slice(items: &[Self], buf: &mut Vec<u8>) {
        buf.reserve(Self::fixed_size() * items.len());
        let mut i = 0;
        while i < items.len() {
            items[i].ssz_append(buf);
            i += 1;
        }
    }

    fn ssz_has_write_fixed() -> bool {
        T::ssz_has_write_fixed()
    }

    // Each item into its own segment of `out`, without an intermediate buffer.
    fn ssz_write_fixed(&self, out: &mut [u8]) {
        let size = T::fixed_size();
        if T::ssz_has_write_fixed() && size != 0 {
            // Indexed `while` instead of `chunks_exact_mut(size).zip(..)`: Aeneas has no
            // model of those iterators. `out` is `size * N` long (the trait requires it), so
            // the segments are the same.
            let mut i = 0;
            while i < self.0.len() {
                let start = i * size;
                self.0[i].ssz_write_fixed(&mut out[start..start + size]);
                i += 1;
            }
        } else {
            // The trait default.
            let mut tmp = Vec::with_capacity(out.len());
            self.ssz_append(&mut tmp);
            out.copy_from_slice(&tmp);
        }
    }
}

// ── SSZ Decoding ──

impl<T: SszDecode, const N: usize> SszDecode for SszVector<T, N> {
    fn is_fixed_size() -> bool {
        T::is_fixed_size()
    }

    fn fixed_size() -> usize {
        if T::is_fixed_size() {
            T::fixed_size() * N
        } else {
            0
        }
    }

    fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        decode_vector(bytes, N).map(Self)
    }

    // The trait's default method, written out here unchanged (see `ssz_append_fixed_slice`).
    fn ssz_decode_fixed_vec(bytes: &[u8]) -> Result<Vec<Self>, DecodeError> {
        let item_size = <Self as SszDecode>::fixed_size();
        assert!(item_size != 0, "chunk size must be non-zero");
        let count = bytes.len() / item_size;
        let mut result = Vec::with_capacity(count);
        let mut i = 0;
        while i < count {
            let start = i * item_size;
            result.push(Self::from_ssz_bytes(&bytes[start..start + item_size])?);
            i += 1;
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    #[test]
    fn try_from_correct_length() {
        let v: SszVector<u16, 3> = SszVector::try_from(vec![1u16, 2, 3]).unwrap();
        assert_eq!(v.len(), 3);
        assert_eq!(&*v, &[1, 2, 3]);
    }

    #[test]
    fn try_from_wrong_length_too_short() {
        let err = SszVector::<u16, 3>::try_from(vec![1u16, 2]).unwrap_err();
        assert_eq!(
            err,
            TypeError::InvalidLength {
                expected: 3,
                got: 2
            }
        );
    }

    #[test]
    fn try_from_wrong_length_too_long() {
        let err = SszVector::<u16, 3>::try_from(vec![1u16, 2, 3, 4]).unwrap_err();
        assert_eq!(
            err,
            TypeError::InvalidLength {
                expected: 3,
                got: 4
            }
        );
    }

    #[test]
    fn try_from_empty_vector_n0() {
        let v: SszVector<u8, 0> = SszVector::try_from(vec![]).unwrap();
        assert!(v.is_empty());
    }

    #[test]
    fn deref_and_index() {
        let v: SszVector<u32, 4> = SszVector::try_from(vec![10, 20, 30, 40]).unwrap();
        assert_eq!(v[0], 10);
        assert_eq!(v[3], 40);
        assert_eq!(&v[1..3], &[20, 30]);
    }

    #[test]
    fn into_iterator() {
        let v: SszVector<u8, 3> = SszVector::try_from(vec![1, 2, 3]).unwrap();
        let collected: Vec<u8> = v.into_iter().collect();
        assert_eq!(collected, vec![1, 2, 3]);
    }

    #[test]
    fn encode_decode_roundtrip_fixed() {
        let v: SszVector<u16, 4> = SszVector::try_from(vec![100, 200, 300, 400]).unwrap();
        let encoded = v.to_ssz();
        assert_eq!(encoded.len(), 8); // 4 * 2 bytes
        let decoded = SszVector::<u16, 4>::from_ssz_bytes(&encoded).unwrap();
        assert_eq!(v, decoded);
    }

    #[test]
    fn encode_decode_roundtrip_variable() {
        // Vec<Vec<u8>> is variable-length
        let inner: Vec<Vec<u8>> = vec![vec![1, 2], vec![3], vec![4, 5, 6]];
        let v: SszVector<Vec<u8>, 3> = SszVector::try_from(inner).unwrap();
        let encoded = v.to_ssz();
        let decoded = SszVector::<Vec<u8>, 3>::from_ssz_bytes(&encoded).unwrap();
        assert_eq!(v, decoded);
    }

    #[test]
    fn decode_wrong_element_count() {
        // 3 items of 2 bytes, where 4 items take 8 bytes.
        let v: SszVector<u16, 3> = SszVector::try_from(vec![1u16, 2, 3]).unwrap();
        let encoded = v.to_ssz();
        let err = SszVector::<u16, 4>::from_ssz_bytes(&encoded).unwrap_err();
        assert_eq!(
            err,
            DecodeError::InvalidFixedLength {
                expected: 8,
                got: 6
            }
        );
    }

    #[derive(Debug)]
    struct FixedTenBytes;

    impl SszDecode for FixedTenBytes {
        fn is_fixed_size() -> bool {
            true
        }

        fn fixed_size() -> usize {
            10
        }

        fn from_ssz_bytes(_bytes: &[u8]) -> Result<Self, DecodeError> {
            panic!("fixed item decoder should not run for a vector of the wrong size")
        }
    }

    #[derive(Debug)]
    struct VariableItem;

    impl SszDecode for VariableItem {
        fn is_fixed_size() -> bool {
            false
        }

        fn fixed_size() -> usize {
            0
        }

        fn from_ssz_bytes(_bytes: &[u8]) -> Result<Self, DecodeError> {
            panic!("variable item decoder should not run for a vector of the wrong count")
        }
    }

    #[test]
    fn decode_rejects_fixed_size_before_items() {
        // 3 items of 10 bytes, where 2 items take 20 bytes.
        let err = SszVector::<FixedTenBytes, 2>::from_ssz_bytes(&[0; 30]).unwrap_err();
        assert_eq!(
            err,
            DecodeError::InvalidFixedLength {
                expected: 20,
                got: 30
            }
        );
    }

    #[test]
    fn decode_rejects_first_offset_before_items() {
        // The first offset says 3 items, where 2 items have a table of 8 bytes.
        let bytes = [12, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0];
        let err = SszVector::<VariableItem, 2>::from_ssz_bytes(&bytes).unwrap_err();
        assert_eq!(
            err,
            DecodeError::InvalidFirstOffset {
                expected: 8,
                got: 12
            }
        );
    }

    #[test]
    fn decode_rejects_input_shorter_than_offset_table() {
        // 2 items need 8 bytes of offsets.
        let err = SszVector::<VariableItem, 2>::from_ssz_bytes(&[8, 0, 0, 0]).unwrap_err();
        assert_eq!(
            err,
            DecodeError::InvalidByteLength {
                expected: 8,
                got: 4
            }
        );
    }

    #[test]
    fn vector_is_fixed_size_when_element_is_fixed() {
        assert!(<SszVector<u64, 10> as SszEncode>::is_fixed_size());
        assert_eq!(<SszVector<u64, 10> as SszEncode>::fixed_size(), 80);
    }

    #[test]
    fn vector_is_variable_size_when_element_is_variable() {
        assert!(!<SszVector<Vec<u8>, 3> as SszEncode>::is_fixed_size());
    }

    #[test]
    fn is_empty_always_false_for_nonzero_n() {
        let v: SszVector<u8, 3> = SszVector::try_from(vec![1, 2, 3]).unwrap();
        assert!(!v.is_empty());
    }

    #[test]
    fn into_inner_returns_underlying_vec() {
        let v: SszVector<u32, 3> = SszVector::try_from(vec![10, 20, 30]).unwrap();
        let inner: Vec<u32> = v.into_inner();
        assert_eq!(inner, vec![10, 20, 30]);
    }

    #[test]
    fn ref_into_iter() {
        let v: SszVector<u32, 4> = SszVector::try_from(vec![1, 2, 3, 4]).unwrap();
        let sum: u32 = (&v).into_iter().sum();
        assert_eq!(sum, 10);
    }

    #[test]
    fn deref_allows_slice_methods() {
        let v: SszVector<u32, 5> = SszVector::try_from(vec![3, 1, 4, 1, 5]).unwrap();
        assert!(v.contains(&4));
        assert_eq!(v.first(), Some(&3));
    }

    #[test]
    fn variable_element_fixed_size_is_zero() {
        assert_eq!(<SszVector<Vec<u8>, 3> as SszEncode>::fixed_size(), 0);
    }

    #[test]
    fn variable_element_encoded_len() {
        let inner: Vec<Vec<u8>> = vec![vec![1, 2], vec![3], vec![4, 5, 6]];
        let v: SszVector<Vec<u8>, 3> = SszVector::try_from(inner).unwrap();
        let encoded = v.to_ssz();
        assert_eq!(v.encoded_len(), encoded.len());
    }

    #[test]
    fn decode_fixed_size_and_variable_size_consistent() {
        // Decode trait should agree with Encode trait
        assert!(<SszVector<u64, 4> as SszDecode>::is_fixed_size());
        assert_eq!(<SszVector<u64, 4> as SszDecode>::fixed_size(), 32);

        assert!(!<SszVector<Vec<u8>, 3> as SszDecode>::is_fixed_size());
        assert_eq!(<SszVector<Vec<u8>, 3> as SszDecode>::fixed_size(), 0);
    }

    #[test]
    fn elements_can_be_mutated_in_place() {
        let mut vector: SszVector<u32, 3> = SszVector::try_from(vec![1, 2, 3]).unwrap();

        vector[0] = 10;
        *vector.get_mut(1).unwrap() = 20;
        for value in vector.iter_mut() {
            *value += 1;
        }

        assert_eq!(&*vector, &[11, 21, 4]);
    }

    #[test]
    fn mutation_cannot_change_the_length() {
        // The point of handing out `&mut [T]` rather than `&mut Vec<T>`: a slice
        // has no way to grow or shrink, so the exactly-`N` invariant holds.
        let mut vector: SszVector<u32, 3> = SszVector::try_from(vec![1, 2, 3]).unwrap();
        vector.reverse();
        assert_eq!(vector.len(), 3);
        assert_eq!(&*vector, &[3, 2, 1]);
    }

    #[test]
    fn mutable_iteration_borrows_the_vector() {
        let mut vector: SszVector<u32, 2> = SszVector::try_from(vec![5, 6]).unwrap();
        for value in &mut vector {
            *value *= 2;
        }
        assert_eq!(&*vector, &[10, 12]);
    }
}
