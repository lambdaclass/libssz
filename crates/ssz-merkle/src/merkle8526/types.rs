//! The traits of 40-byte roots, the basic types, and the roots of sequences.
//!
//! A type has a 40-byte root when it implements [`HashTreeRoot40`]: the basic types here, and in
//! `libssz-types` the `Shake` wrappers and the containers that `#[derive(HashTreeRoot40)]`
//! generates. None of them implements the SHA-256 `HashTreeRoot`, and no SHA-256 type implements
//! `HashTreeRoot40`, so a tree never mixes the two hash functions (EIP-8526).
//!
//! That guarantee covers these implementations only. A handwritten `HashTreeRoot40` is trusted:
//! the traits cannot see how it hashes, so an implementation that wraps a SHA-256 type, hashes
//! with SHA-256, or lays out its tree differently from its [`SszSchema40`](super::SszSchema40)
//! gives a wrong root, a wrong compatibility verdict and wrong proof paths, without any error.
//!
//! An element of a vector or a list implements [`Element40`], whose `Strategy` decides how a
//! sequence of it becomes chunks: [`DenseBasic`] and [`WideBasic`] values are packed, [`Composite`]
//! values contribute their roots. A raw `[u8; N]` is neither: a byte vector of a SHAKE256/320
//! type is `ShakeBytes<N>`, so that its root is not taken for a basic value or for a SHA-256 one.

use alloc::vec::Vec;

use super::{
    chunk_count_basic_40, merkleize_40, merkleize_basic_40, merkleize_basic_progressive_40,
    merkleize_progressive_40, mix_in_length_40, try_vec_with_capacity, Merkle40Error, Node40,
    Schema40, SszSchema40, ZERO_NODE_40,
};

/// The 40-byte EIP-8526 SHAKE256/320 `hash_tree_root` of a value.
///
/// A basic value's root is its serialization, right-padded with zeros to 40 bytes, which is its
/// root with `hash=Hasher.shake256_320`.
///
/// Implementing it by hand is a promise that the root is the EIP-8526 root of the type, with
/// SHAKE256/320 all the way down: the compile-time checks of this crate and of `libssz-types`
/// only see the trait. Prefer `#[derive(HashTreeRoot40)]` and the `Shake` wrappers.
pub trait HashTreeRoot40 {
    /// The root, or why it cannot be computed (an invalid selector or `active_fields`, a length
    /// over a limit, or an allocation failure).
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error>;
}

mod sealed {
    pub trait Basic {}
    pub trait Strategy {}
}

/// An SSZ basic type: `bool`, `uint8` to `uint256`. Sealed.
///
/// `[u8; 32]` is a byte vector, not a basic type, and does not implement it; a `uint256` is a
/// [`Uint256`].
pub trait Basic40: Copy + sealed::Basic {
    /// `size_of(B)`: 1, 2, 4, 8, 16 or 32 bytes.
    const SIZE: usize;

    /// Writes the little-endian serialization to `out`, which has [`Self::SIZE`] bytes.
    fn write_le(&self, out: &mut [u8]);
}

/// How a sequence of an element type becomes chunks. Sealed: [`DenseBasic`], [`WideBasic`] and
/// [`Composite`].
pub trait Strategy40<T>: sealed::Strategy {
    /// The root of `items` before any length is mixed in: a tree of the chunks of `limit`
    /// elements, or of `items` alone without a limit.
    #[doc(hidden)]
    fn items_root(items: &[T], limit: Option<usize>) -> Result<Node40, Merkle40Error>;

    /// The progressive root of `items`, before the length is mixed in.
    #[doc(hidden)]
    fn items_root_progressive(items: &[T]) -> Result<Node40, Merkle40Error>;
}

/// Basic values of at most 8 bytes, `40 / size_of(B)` to a chunk with no padding but the last.
#[derive(Debug)]
pub enum DenseBasic {}

/// `uint128` and `uint256` values: 32 bytes to a chunk, then 8 zero bytes.
#[derive(Debug)]
pub enum WideBasic {}

/// Composite values: one chunk each, their root.
#[derive(Debug)]
pub enum Composite {}

impl sealed::Strategy for DenseBasic {}
impl sealed::Strategy for WideBasic {}
impl sealed::Strategy for Composite {}

/// An element type of a SHAKE256/320 vector or list.
///
/// `#[derive(HashTreeRoot40)]` implements it for containers and unions, with the
/// [`Composite`] strategy; `libssz-types` implements it for its `Shake` wrappers.
pub trait Element40: HashTreeRoot40 + Sized {
    /// How a sequence of this type becomes chunks.
    type Strategy: Strategy40<Self>;
}

/// The element limit of a sequence as a chunk limit for `T`.
fn basic_chunk_limit<T: Basic40>(
    len: usize,
    limit: Option<usize>,
) -> Result<Option<usize>, Merkle40Error> {
    match limit {
        Some(l) => {
            if len > l {
                return Err(Merkle40Error::LengthExceedsLimit);
            }
            Ok(Some(chunk_count_basic_40::<T>(l)))
        }
        None => Ok(Some(chunk_count_basic_40::<T>(len))),
    }
}

impl<T: Basic40> Strategy40<T> for DenseBasic {
    fn items_root(items: &[T], limit: Option<usize>) -> Result<Node40, Merkle40Error> {
        merkleize_basic_40(items, basic_chunk_limit::<T>(items.len(), limit)?)
    }

    fn items_root_progressive(items: &[T]) -> Result<Node40, Merkle40Error> {
        merkleize_basic_progressive_40(items)
    }
}

impl<T: Basic40> Strategy40<T> for WideBasic {
    fn items_root(items: &[T], limit: Option<usize>) -> Result<Node40, Merkle40Error> {
        merkleize_basic_40(items, basic_chunk_limit::<T>(items.len(), limit)?)
    }

    fn items_root_progressive(items: &[T]) -> Result<Node40, Merkle40Error> {
        merkleize_basic_progressive_40(items)
    }
}

/// The roots of `items`, one per element.
fn element_roots<T: HashTreeRoot40>(items: &[T]) -> Result<Vec<Node40>, Merkle40Error> {
    let mut roots = try_vec_with_capacity(items.len())?;
    let mut i = 0;
    while i < items.len() {
        roots.push(items[i].hash_tree_root_40()?);
        i += 1;
    }
    Ok(roots)
}

impl<T: HashTreeRoot40> Strategy40<T> for Composite {
    fn items_root(items: &[T], limit: Option<usize>) -> Result<Node40, Merkle40Error> {
        if let Some(l) = limit {
            if items.len() > l {
                return Err(Merkle40Error::LengthExceedsLimit);
            }
        }
        let roots = element_roots(items)?;
        merkleize_40(&roots, limit)
    }

    fn items_root_progressive(items: &[T]) -> Result<Node40, Merkle40Error> {
        let roots = element_roots(items)?;
        merkleize_progressive_40(&roots)
    }
}

/// The root of a `Vector(hash=Hasher.shake256_320)[T, N]` holding `items`, `N = items.len()`.
///
/// [`Merkle40Error::InvalidDeclaration`] for no item: a vector of length 0 is no SSZ type.
pub fn vector_root_40<T: Element40>(items: &[T]) -> Result<Node40, Merkle40Error> {
    if items.is_empty() {
        return Err(Merkle40Error::InvalidDeclaration);
    }
    <T::Strategy as Strategy40<T>>::items_root(items, None)
}

/// The root of a `List(hash=Hasher.shake256_320)[T, limit]` holding `items`: the tree of the
/// chunks of `limit` elements, with the length mixed in.
pub fn list_root_40<T: Element40>(items: &[T], limit: usize) -> Result<Node40, Merkle40Error> {
    let root = <T::Strategy as Strategy40<T>>::items_root(items, Some(limit))?;
    Ok(mix_in_length_40(&root, items.len()))
}

/// The root of a `ProgressiveList(hash=Hasher.shake256_320)[T]` holding `items` (EIP-7916): the
/// progressive tree, with the length mixed in.
pub fn progressive_list_root_40<T: Element40>(items: &[T]) -> Result<Node40, Merkle40Error> {
    let root = <T::Strategy as Strategy40<T>>::items_root_progressive(items)?;
    Ok(mix_in_length_40(&root, items.len()))
}

/// A `uint256`, as its 32 little-endian bytes.
///
/// A basic type, unlike the byte vector `[u8; 32]`: a sequence of them is packed, one value and
/// 8 zero bytes to a chunk, where a sequence of byte vectors holds their roots.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Uint256(pub [u8; 32]);

/// The root of a basic value: its serialization, right-padded with zeros to 40 bytes.
#[inline]
fn basic_root<T: Basic40>(value: &T) -> Node40 {
    let mut node = ZERO_NODE_40;
    value.write_le(&mut node[..T::SIZE]);
    node
}

/// `Basic40`, `HashTreeRoot40`, `Element40` and `SszSchema40` for an unsigned integer.
macro_rules! basic_uint {
    ($t:ty, $size:expr, $strategy:ty) => {
        impl sealed::Basic for $t {}

        impl Basic40 for $t {
            const SIZE: usize = $size;

            #[inline]
            fn write_le(&self, out: &mut [u8]) {
                out.copy_from_slice(&self.to_le_bytes());
            }
        }

        impl HashTreeRoot40 for $t {
            #[inline]
            fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
                Ok(basic_root(self))
            }
        }

        impl Element40 for $t {
            type Strategy = $strategy;
        }

        impl SszSchema40 for $t {
            const SCHEMA_40: Schema40 = Schema40::Uint($size);
        }
    };
}

basic_uint!(u8, 1, DenseBasic);
basic_uint!(u16, 2, DenseBasic);
basic_uint!(u32, 4, DenseBasic);
basic_uint!(u64, 8, DenseBasic);
basic_uint!(u128, 16, WideBasic);

impl sealed::Basic for bool {}

impl Basic40 for bool {
    const SIZE: usize = 1;

    #[inline]
    fn write_le(&self, out: &mut [u8]) {
        out[0] = *self as u8;
    }
}

impl HashTreeRoot40 for bool {
    #[inline]
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        Ok(basic_root(self))
    }
}

impl Element40 for bool {
    type Strategy = DenseBasic;
}

impl SszSchema40 for bool {
    const SCHEMA_40: Schema40 = Schema40::Bool;
}

impl sealed::Basic for Uint256 {}

impl Basic40 for Uint256 {
    const SIZE: usize = 32;

    #[inline]
    fn write_le(&self, out: &mut [u8]) {
        out.copy_from_slice(&self.0);
    }
}

impl HashTreeRoot40 for Uint256 {
    #[inline]
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        Ok(basic_root(self))
    }
}

impl Element40 for Uint256 {
    type Strategy = WideBasic;
}

impl SszSchema40 for Uint256 {
    const SCHEMA_40: Schema40 = Schema40::Uint(32);
}

impl libssz::SszEncode for Uint256 {
    fn is_fixed_size() -> bool {
        true
    }

    fn fixed_size() -> usize {
        32
    }

    fn encoded_len(&self) -> usize {
        32
    }

    fn ssz_append(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.0);
    }
}

impl libssz::SszDecode for Uint256 {
    fn is_fixed_size() -> bool {
        true
    }

    fn fixed_size() -> usize {
        32
    }

    fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, libssz::DecodeError> {
        if bytes.len() != 32 {
            return Err(libssz::DecodeError::InvalidFixedLength {
                expected: 32,
                got: bytes.len(),
            });
        }
        let mut value = [0u8; 32];
        value.copy_from_slice(bytes);
        Ok(Uint256(value))
    }
}

#[cfg(feature = "ethereum_types")]
mod u256 {
    use super::*;
    use ethereum_types::U256;

    impl sealed::Basic for U256 {}

    impl Basic40 for U256 {
        const SIZE: usize = 32;

        #[inline]
        fn write_le(&self, out: &mut [u8]) {
            out.copy_from_slice(&self.to_little_endian());
        }
    }

    impl HashTreeRoot40 for U256 {
        #[inline]
        fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
            Ok(basic_root(self))
        }
    }

    impl Element40 for U256 {
        type Strategy = WideBasic;
    }

    impl SszSchema40 for U256 {
        const SCHEMA_40: Schema40 = Schema40::Uint(32);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basic_roots_are_padded_values() {
        let mut expected = ZERO_NODE_40;
        expected[..8].copy_from_slice(&1u64.to_le_bytes());
        assert_eq!(1u64.hash_tree_root_40(), Ok(expected));
        let mut expected = ZERO_NODE_40;
        expected[0] = 1;
        assert_eq!(true.hash_tree_root_40(), Ok(expected));
        assert_eq!(
            Uint256([9; 32]).hash_tree_root_40().unwrap()[32..],
            [0u8; 8]
        );
    }

    #[test]
    fn basic_schemas() {
        assert_eq!(bool::SCHEMA_40, Schema40::Bool);
        assert_eq!(u8::SCHEMA_40, Schema40::Uint(1));
        assert_eq!(u16::SCHEMA_40, Schema40::Uint(2));
        assert_eq!(u32::SCHEMA_40, Schema40::Uint(4));
        assert_eq!(u64::SCHEMA_40, Schema40::Uint(8));
        assert_eq!(u128::SCHEMA_40, Schema40::Uint(16));
        assert_eq!(Uint256::SCHEMA_40, Schema40::Uint(32));
    }

    #[test]
    fn empty_vectors_have_no_root() {
        assert_eq!(
            vector_root_40::<u8>(&[]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            vector_root_40::<Uint256>(&[]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            vector_root_40::<bool>(&[]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert!(vector_root_40(&[0u8]).is_ok());
    }

    #[test]
    fn list_limits_are_checked() {
        assert_eq!(
            list_root_40(&[1u64, 2, 3], 2),
            Err(Merkle40Error::LengthExceedsLimit)
        );
        assert_eq!(
            list_root_40(&[Uint256::default(); 3], 2),
            Err(Merkle40Error::LengthExceedsLimit)
        );
        // `usize::MAX` elements are a tree of height 62 for `uint64`: no overflow.
        assert!(list_root_40::<u64>(&[], usize::MAX).is_ok());
    }
}
