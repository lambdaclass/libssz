use alloc::vec::Vec;
use core::ops::{Deref, DerefMut, Index, IndexMut};
use libssz::{DecodeError, SszDecode, SszEncode};
use libssz_merkle::{merkleize_progressive, mix_in_length, pack, HashTreeRoot, Node, Sha256Hasher};

/// A progressive list: ordered variable-length homogeneous collection **without limit**.
///
/// Serialization is identical to `List[type, N]` / `Vec<T>`.
/// Merkleization uses progressive merkleization (EIP-7916) instead of a fixed binary tree.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProgressiveList<T>(Vec<T>);

impl<T> ProgressiveList<T> {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn push(&mut self, value: T) {
        self.0.push(value);
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn into_inner(self) -> Vec<T> {
        self.0
    }
}

impl<T> Default for ProgressiveList<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Deref for ProgressiveList<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

/// Mutable access to the elements, but not to the length.
///
/// A `&mut [T]` cannot grow or shrink, so handing one out cannot break the
/// invariant that a `ProgressiveList` holds its elements in `Vec` order;
/// growing still has to go through [`ProgressiveList::push`]. This is what
/// lets a consumer mutate an element in place (`list[i] = x`, `iter_mut`,
/// `get_mut`, `sort`) instead of having to take the inner `Vec` apart and
/// rebuild it, which would be O(n) per mutation.
impl<T> DerefMut for ProgressiveList<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.0
    }
}

impl<T, I: core::slice::SliceIndex<[T]>> Index<I> for ProgressiveList<T> {
    type Output = I::Output;

    fn index(&self, index: I) -> &Self::Output {
        &self.0[index]
    }
}

impl<T, I: core::slice::SliceIndex<[T]>> IndexMut<I> for ProgressiveList<T> {
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        &mut self.0[index]
    }
}

impl<T> From<Vec<T>> for ProgressiveList<T> {
    fn from(v: Vec<T>) -> Self {
        Self(v)
    }
}

impl<T> IntoIterator for ProgressiveList<T> {
    type Item = T;
    type IntoIter = alloc::vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a ProgressiveList<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

// ── SszEncode: delegate to Vec<T> ──

impl<T: SszEncode> SszEncode for ProgressiveList<T> {
    fn is_fixed_size() -> bool {
        false
    }

    fn fixed_size() -> usize {
        0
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

    // The trait's default method, written out here unchanged.
    // Aeneas cannot translate an implementation that relies on the default.
    // The default's loop takes the whole implementation, which `impl_def` cannot unroll.
    fn ssz_append_fixed_slice(items: &[Self], buf: &mut Vec<u8>) {
        buf.reserve(Self::fixed_size() * items.len());
        let mut i = 0;
        while i < items.len() {
            items[i].ssz_append(buf);
            i += 1;
        }
    }
}

// ── SszDecode: delegate to Vec<T> (no limit to check) ──

impl<T: SszDecode> SszDecode for ProgressiveList<T> {
    fn is_fixed_size() -> bool {
        false
    }

    fn fixed_size() -> usize {
        0
    }

    fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        let vec = Vec::<T>::from_ssz_bytes(bytes)?;
        Ok(Self(vec))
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

// ── HashTreeRoot: progressive merkleization ──
// mix_in_length(merkleize_progressive(chunks), len)

impl<T: HashTreeRoot + SszEncode> HashTreeRoot for ProgressiveList<T> {
    fn hash_tree_root(&self, hasher: &impl Sha256Hasher) -> Node {
        let length = self.len();

        let chunks: Vec<Node> = if T::is_basic_type() {
            pack(&crate::hash_tree_root::basic_items_bytes(&self.0))
        } else {
            let mut roots = alloc::vec![[0u8; 32]; self.0.len()];
            libssz_merkle::hash_tree_roots(&self.0, hasher, &mut roots);
            roots
        };

        let root = merkleize_progressive(hasher, &chunks);
        mix_in_length(hasher, &root, length)
    }
}
