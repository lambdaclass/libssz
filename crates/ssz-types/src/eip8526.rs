//! EIP-8526: SSZ types with `hash=Hasher.shake256_320`, whose Merkle trees have 40-byte chunks and
//! nodes.
//!
//! [`Shake<T>`] wraps a collection of this crate, or a byte array, and gives it the 40-byte root
//! of EIP-8526 ([`HashTreeRoot40`]) in place of the SHA-256 one. Its serialization is that of
//! `T`. Containers and unions get theirs from `#[derive(HashTreeRoot40)]` with
//! `#[ssz(hash = "shake256_320")]`.
//!
//! A type has one hash function, and so does everything it contains (EIP-8526). The traits
//! enforce it at compile time: [`Shake<T>`] implements [`HashTreeRoot40`] and not the SHA-256
//! [`HashTreeRoot`](libssz_merkle::HashTreeRoot), its elements must implement [`Element40`], and
//! no SHA-256 type does. A SHA-256 list of SHAKE256/320 byte vectors has no root:
//!
//! ```compile_fail
//! use libssz_merkle::{HashTreeRoot, Sha2Hasher};
//! use libssz_types::eip8526::ShakeBytes;
//! use libssz_types::SszList;
//!
//! let list: SszList<ShakeBytes<80>, 4> = SszList::new();
//! list.hash_tree_root(&Sha2Hasher);
//! ```
//!
//! Nor has a SHAKE256/320 list of raw byte arrays, which are SHA-256 byte vectors:
//!
//! ```compile_fail
//! use libssz_merkle::merkle8526::HashTreeRoot40;
//! use libssz_types::eip8526::Shake;
//! use libssz_types::SszList;
//!
//! let list: Shake<SszList<[u8; 80], 4>> = Shake(SszList::new());
//! list.hash_tree_root_40();
//! ```
//!
//! and, since `Shake<T>` only has the codec of `T` when it has a 40-byte root, it neither
//! encodes nor decodes:
//!
//! ```compile_fail
//! use libssz::SszEncode;
//! use libssz_types::eip8526::ShakeList;
//! use libssz_types::SszList;
//!
//! let list: ShakeList<[u8; 80], 4> = libssz_types::eip8526::Shake(SszList::new());
//! list.to_ssz();
//! ```
//!
//! ```compile_fail
//! use libssz::SszDecode;
//! use libssz_types::eip8526::ShakeList;
//!
//! let _ = ShakeList::<[u8; 80], 4>::from_ssz_bytes(&[]);
//! ```
//!
//! while both hash functions, each on its own, give a root:
//!
//! ```
//! use libssz_merkle::merkle8526::HashTreeRoot40;
//! use libssz_merkle::{HashTreeRoot, Sha2Hasher};
//! use libssz_types::eip8526::{ShakeBytes, ShakeList};
//! use libssz_types::SszList;
//!
//! let shake: ShakeList<ShakeBytes<80>, 4> = ShakeList::default();
//! assert!(shake.hash_tree_root_40().is_ok());
//! let sha: SszList<[u8; 80], 4> = SszList::new();
//! sha.hash_tree_root(&Sha2Hasher);
//! ```
//!
//! A SHAKE256/320 list has no SHA-256 root either, not even through its inner list:
//!
//! ```compile_fail
//! use libssz_merkle::{HashTreeRoot, Sha2Hasher};
//! use libssz_types::eip8526::ShakeList;
//!
//! let list: ShakeList<u64, 4> = ShakeList::default();
//! list.hash_tree_root(&Sha2Hasher);
//! ```
//!
//! A raw `[u8; 32]` is a byte vector, not a basic `uint256`, so it does not pack:
//!
//! ```compile_fail
//! fn basic<T: libssz_merkle::merkle8526::Basic40>() {}
//! basic::<[u8; 32]>();
//! ```
//!
//! ```
//! fn basic<T: libssz_merkle::merkle8526::Basic40>() {}
//! basic::<libssz_merkle::merkle8526::Uint256>();
//! ```
//!
//! The derive asks for the hash function, and its fields must have it:
//!
//! ```compile_fail
//! use libssz_types::eip8526::HashTreeRoot40;
//!
//! #[derive(HashTreeRoot40)]
//! struct NoHash {
//!     x: u64,
//! }
//! ```
//!
//! ```compile_fail
//! use libssz_types::eip8526::HashTreeRoot40;
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320")]
//! struct RawBytes {
//!     root: [u8; 32],
//! }
//! ```
//!
//! ```compile_fail
//! use libssz_types::eip8526::HashTreeRoot40;
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
//! enum Selector0 {
//!     #[ssz(selector = 0)]
//!     A(u64),
//! }
//! ```
//!
//! ```compile_fail
//! use libssz_types::eip8526::HashTreeRoot40;
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0])]
//! struct TrailingGap {
//!     a: u64,
//! }
//! ```
//!
//! ```compile_fail
//! use libssz_derive::HashTreeRoot;
//!
//! #[derive(HashTreeRoot)]
//! #[ssz(hash = "shake256_320")]
//! struct WrongDerive {
//!     x: u64,
//! }
//! ```
//!
//! A compatible union is a SHAKE256/320 type: the SHA-256 derive refuses it.
//!
//! ```compile_fail
//! use libssz_derive::HashTreeRoot;
//!
//! #[derive(HashTreeRoot)]
//! #[ssz(enum_behaviour = "compatible_union")]
//! enum Sha256CompatibleUnion {
//!     #[ssz(selector = 1)]
//!     A(u64),
//! }
//! ```
//!
//! No derive reads an `#[ssz(...)]` attribute on a field, so one is refused rather than ignored:
//!
//! ```compile_fail
//! use libssz_types::eip8526::HashTreeRoot40;
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320")]
//! struct FieldAttribute {
//!     #[ssz(skip)]
//!     x: u64,
//! }
//! ```
//!
//! The options of a compatible union must be compatible with each other (EIP-8016): here a
//! `ByteVector[32]` and a `Vector[uint8, 32]`, which are the same type. Options that are not,
//! such as a `uint64` and a container, give [`Merkle40Error::IncompatibleOptions`] for every
//! value instead of a root.
//!
//! ```
//! use libssz_merkle::merkle8526::{Merkle40Error, HashTreeRoot40 as _};
//! use libssz_types::eip8526::{HashTreeRoot40, Shake, ShakeBytes, ShakeVector};
//! use libssz_types::SszVector;
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320")]
//! struct Valid {
//!     x: u64,
//!     root: ShakeBytes<32>,
//! }
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
//! enum Options {
//!     #[ssz(selector = 1)]
//!     A(ShakeBytes<32>),
//!     #[ssz(selector = 127)]
//!     B(ShakeVector<u8, 32>),
//! }
//!
//! #[derive(HashTreeRoot40)]
//! #[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
//! enum Incompatible {
//!     #[ssz(selector = 1)]
//!     A(u64),
//!     #[ssz(selector = 127)]
//!     B(Valid),
//! }
//!
//! assert!(Valid { x: 1, root: ShakeBytes::default() }.hash_tree_root_40().is_ok());
//! assert!(Options::A(Shake([7; 32])).hash_tree_root_40().is_ok());
//! let vector = SszVector::try_from(vec![7u8; 32]).unwrap();
//! assert!(Options::B(Shake(vector)).hash_tree_root_40().is_ok());
//! assert_eq!(
//!     Incompatible::A(1).hash_tree_root_40(),
//!     Err(Merkle40Error::IncompatibleOptions)
//! );
//! ```
//!
//! # Trust boundary
//!
//! These checks hold for the implementations of this crate and of the derive. A handwritten
//! [`HashTreeRoot40`] is taken at its word: it may wrap a SHA-256 type or hash differently, and
//! nothing notices. So may a handwritten [`SszSchema40`], which the compatibility checks and the
//! proof paths read in place of the tree. Implement both only for a type whose root is the
//! EIP-8526 SHAKE256/320 root of the tree its schema describes.

use alloc::vec::Vec;

use libssz::{DecodeError, SszDecode, SszEncode};
pub use libssz_derive::HashTreeRoot40;
pub use libssz_merkle::merkle8526::HashTreeRoot40;
use libssz_merkle::merkle8526::{
    chunk_count_bits_40, chunk_count_bytes_40, list_root_40, merkleize_bits_40,
    merkleize_bits_progressive_40, merkleize_bytes_40, mix_in_length_40, progressive_list_root_40,
    vector_root_40, Composite, Element40, Merkle40Error, Node40, Schema40, SszSchema40,
};

use crate::{ProgressiveBitlist, ProgressiveList, SszBitlist, SszBitvector, SszList, SszVector};

/// `T` with `hash=Hasher.shake256_320`: the same serialization, and the 40-byte root of
/// EIP-8526.
///
/// It does not dereference to `T`, so that a SHA-256 method of `T` is not called by accident;
/// `.0` is the inner value.
#[repr(transparent)]
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct Shake<T>(pub T);

impl<T> Shake<T> {
    /// The inner value.
    pub fn into_inner(self) -> T {
        self.0
    }
}

impl<T> From<T> for Shake<T> {
    fn from(value: T) -> Self {
        Shake(value)
    }
}

/// `Vector(hash=Hasher.shake256_320)[T, N]`.
pub type ShakeVector<T, const N: usize> = Shake<SszVector<T, N>>;
/// `List(hash=Hasher.shake256_320)[T, N]`.
pub type ShakeList<T, const N: usize> = Shake<SszList<T, N>>;
/// `Bitvector(hash=Hasher.shake256_320)[N]`.
pub type ShakeBitvector<const N: usize> = Shake<SszBitvector<N>>;
/// `Bitlist(hash=Hasher.shake256_320)[N]`.
pub type ShakeBitlist<const N: usize> = Shake<SszBitlist<N>>;
/// `ProgressiveList(hash=Hasher.shake256_320)[T]` (EIP-7916).
pub type ShakeProgressiveList<T> = Shake<ProgressiveList<T>>;
/// `ProgressiveBitlist(hash=Hasher.shake256_320)` (EIP-7916).
pub type ShakeProgressiveBitlist = Shake<ProgressiveBitlist>;
/// `ByteVector(hash=Hasher.shake256_320)[N]`, `BytesN(hash=Hasher.shake256_320)`.
pub type ShakeBytes<const N: usize> = Shake<[u8; N]>;
/// `Root(hash=Hasher.shake256_320)`: `Bytes40(hash=Hasher.shake256_320)`.
pub type ShakeRoot = ShakeBytes<40>;

/// The collections that `Shake` wraps, with their fixed size computed without wrapping around.
mod sealed {
    use libssz::{SszDecode, SszEncode};

    /// The encoded fixed size; a vector checks its multiplication.
    pub trait EncodeSize: SszEncode {
        fn checked_fixed_size() -> usize {
            <Self as SszEncode>::fixed_size()
        }
    }

    /// The decoded fixed size; a vector checks its multiplication.
    pub trait DecodeSize: SszDecode {
        fn checked_fixed_size() -> usize {
            <Self as SszDecode>::fixed_size()
        }
    }
}

/// The fixed size of `Vector[T, n]` with fixed-size elements: `n` elements of `size` bytes.
///
/// The callers only ask for the size of a fixed-size element, and give 0 for a vector of
/// variable-size elements without calling `T::fixed_size`, which such an element need not
/// implement.
///
/// # Panics
///
/// When `size * n` overflows `usize`: such a type has no serialization, and a wrapped size would
/// give its encoding and its decoding the wrong offsets.
fn vector_fixed_size(size: usize, n: usize) -> usize {
    match size.checked_mul(n) {
        Some(total) => total,
        None => {
            panic!("the fixed size of a vector of {n} elements of {size} bytes overflows usize")
        }
    }
}

impl<const N: usize> sealed::EncodeSize for [u8; N] {}
impl<T: SszEncode, const N: usize> sealed::EncodeSize for SszVector<T, N> {
    fn checked_fixed_size() -> usize {
        if !T::is_fixed_size() {
            return 0;
        }
        vector_fixed_size(T::fixed_size(), N)
    }
}
impl<T: SszEncode, const N: usize> sealed::EncodeSize for SszList<T, N> {}
impl<T: SszEncode> sealed::EncodeSize for ProgressiveList<T> {}
impl<const N: usize> sealed::EncodeSize for SszBitvector<N> {}
impl<const N: usize> sealed::EncodeSize for SszBitlist<N> {}
impl sealed::EncodeSize for ProgressiveBitlist {}

impl<const N: usize> sealed::DecodeSize for [u8; N] {}
impl<T: SszDecode, const N: usize> sealed::DecodeSize for SszVector<T, N> {
    fn checked_fixed_size() -> usize {
        if !T::is_fixed_size() {
            return 0;
        }
        vector_fixed_size(T::fixed_size(), N)
    }
}
impl<T: SszDecode, const N: usize> sealed::DecodeSize for SszList<T, N> {}
impl<T: SszDecode> sealed::DecodeSize for ProgressiveList<T> {}
impl<const N: usize> sealed::DecodeSize for SszBitvector<N> {}
impl<const N: usize> sealed::DecodeSize for SszBitlist<N> {}
impl sealed::DecodeSize for ProgressiveBitlist {}

// The serialization does not depend on the hash function: every method is `T`'s, but the fixed
// size of a vector, whose multiplication is checked. Only a `Shake<T>` with a 40-byte root has
// one, so that a type that mixes hash functions, such as a `ShakeList` of raw byte arrays, does
// not encode or decode either.
impl<T: sealed::EncodeSize> SszEncode for Shake<T>
where
    Shake<T>: HashTreeRoot40,
{
    fn is_fixed_size() -> bool {
        T::is_fixed_size()
    }

    fn fixed_size() -> usize {
        <T as sealed::EncodeSize>::checked_fixed_size()
    }

    fn encoded_len(&self) -> usize {
        self.0.encoded_len()
    }

    fn ssz_append(&self, buf: &mut Vec<u8>) {
        self.0.ssz_append(buf);
    }

    fn to_ssz(&self) -> Vec<u8> {
        self.0.to_ssz()
    }

    fn ssz_has_write_fixed() -> bool {
        T::ssz_has_write_fixed()
    }

    fn ssz_write_fixed(&self, out: &mut [u8]) {
        self.0.ssz_write_fixed(out);
    }
}

impl<T: sealed::DecodeSize> SszDecode for Shake<T>
where
    Shake<T>: HashTreeRoot40,
{
    fn is_fixed_size() -> bool {
        T::is_fixed_size()
    }

    fn fixed_size() -> usize {
        <T as sealed::DecodeSize>::checked_fixed_size()
    }

    fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        T::from_ssz_bytes(bytes).map(Shake)
    }
}

// `ByteVector[0]`, `Vector[T, 0]` and `Bitvector[0]` are illegal types: their roots are
// `InvalidDeclaration`, not the zero chunk. Empty lists and bitlists are legal values.
impl<const N: usize> HashTreeRoot40 for Shake<[u8; N]> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        if N == 0 {
            return Err(Merkle40Error::InvalidDeclaration);
        }
        merkleize_bytes_40(&self.0, Some(chunk_count_bytes_40(N)))
    }
}

impl<T: Element40, const N: usize> HashTreeRoot40 for Shake<SszVector<T, N>> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        if N == 0 {
            return Err(Merkle40Error::InvalidDeclaration);
        }
        vector_root_40(&self.0)
    }
}

impl<T: Element40, const N: usize> HashTreeRoot40 for Shake<SszList<T, N>> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        list_root_40(&self.0, N)
    }
}

impl<T: Element40> HashTreeRoot40 for Shake<ProgressiveList<T>> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        progressive_list_root_40(&self.0)
    }
}

impl<const N: usize> HashTreeRoot40 for Shake<SszBitvector<N>> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        if N == 0 {
            return Err(Merkle40Error::InvalidDeclaration);
        }
        merkleize_bits_40(self.0.as_bytes(), N, Some(chunk_count_bits_40(N)))
    }
}

impl<const N: usize> HashTreeRoot40 for Shake<SszBitlist<N>> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        let len = self.0.len();
        let root = merkleize_bits_40(self.0.as_bytes(), len, Some(chunk_count_bits_40(N)))?;
        Ok(mix_in_length_40(&root, len))
    }
}

impl HashTreeRoot40 for Shake<ProgressiveBitlist> {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        let len = self.0.len();
        let root = merkleize_bits_progressive_40(self.0.as_bytes(), len)?;
        Ok(mix_in_length_40(&root, len))
    }
}

impl<const N: usize> Element40 for Shake<[u8; N]> {
    type Strategy = Composite;
}

impl<T: Element40, const N: usize> Element40 for Shake<SszVector<T, N>> {
    type Strategy = Composite;
}

impl<T: Element40, const N: usize> Element40 for Shake<SszList<T, N>> {
    type Strategy = Composite;
}

impl<T: Element40> Element40 for Shake<ProgressiveList<T>> {
    type Strategy = Composite;
}

impl<const N: usize> Element40 for Shake<SszBitvector<N>> {
    type Strategy = Composite;
}

impl<const N: usize> Element40 for Shake<SszBitlist<N>> {
    type Strategy = Composite;
}

impl Element40 for Shake<ProgressiveBitlist> {
    type Strategy = Composite;
}

impl<const N: usize> SszSchema40 for Shake<[u8; N]> {
    const SCHEMA_40: Schema40 = Schema40::ByteVector(N);
}

impl<T: Element40 + SszSchema40, const N: usize> SszSchema40 for Shake<SszVector<T, N>> {
    const SCHEMA_40: Schema40 = Schema40::Vector(&T::SCHEMA_40, N);
}

impl<T: Element40 + SszSchema40, const N: usize> SszSchema40 for Shake<SszList<T, N>> {
    const SCHEMA_40: Schema40 = Schema40::List(&T::SCHEMA_40, N);
}

impl<T: Element40 + SszSchema40> SszSchema40 for Shake<ProgressiveList<T>> {
    const SCHEMA_40: Schema40 = Schema40::ProgressiveList(&T::SCHEMA_40);
}

impl<const N: usize> SszSchema40 for Shake<SszBitvector<N>> {
    const SCHEMA_40: Schema40 = Schema40::Bitvector(N);
}

impl<const N: usize> SszSchema40 for Shake<SszBitlist<N>> {
    const SCHEMA_40: Schema40 = Schema40::Bitlist(N);
}

impl SszSchema40 for Shake<ProgressiveBitlist> {
    const SCHEMA_40: Schema40 = Schema40::ProgressiveBitlist;
}
