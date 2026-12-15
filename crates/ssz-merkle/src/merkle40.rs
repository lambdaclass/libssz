//! 40-byte (320-bit) SSZ Merkleization with FIPS 202 SHAKE256-320 and legacy Keccak-320.
//!
//! Supports both leaf-packing modes:
//! - [`PackingMode40::Padded32`]: 32 data bytes right-padded with 8 zero bytes to 40 bytes.
//! - [`PackingMode40::Packed40`]: 40 data bytes packed directly per 40-byte leaf chunk.
//!
//! Each hash primitive has its own concrete hasher type and dedicated 65-entry zero-hash table
//! so primitives and zero subtrees cannot be mixed.

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

#[cfg(any(feature = "shake256-40", feature = "keccak-40"))]
use crate::keccak40;

include!(concat!(env!("OUT_DIR"), "/zero_hashes_40.rs"));

/// A 40-byte (320-bit) SSZ Merkle tree node.
pub type Node40 = [u8; 40];

/// The all-zero 40-byte SSZ Merkle node.
pub const ZERO_NODE_40: Node40 = [0u8; 40];

/// Leaf-packing mode for 40-byte SSZ Merkleization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackingMode40 {
    /// Pack 32 data bytes per leaf, right-padded with 8 zero bytes to 40 bytes.
    Padded32,
    /// Pack 40 data bytes directly per 40-byte leaf chunk.
    Packed40,
}

/// Errors returned by checked 40-byte SSZ Merkleization and decoding operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Merkle40Error {
    /// Chunk count exceeds the declared Merkle tree capacity limit.
    ChunkCountExceedsLimit,
    /// Union selector is outside the valid EIP-8016 range `1..=127`.
    InvalidSelector,
    /// Active-fields bitvector is empty, exceeds 256 bits, or ends with `false`.
    InvalidActiveFields,
    /// Input bytes violate canonical SSZ encoding rules.
    InvalidEncoding,
}

/// A 256-bit unsigned integer stored in SSZ little-endian byte order.
///
/// Distinct from `[u8; 32]` (`ByteVector[32]`): `Uint256` is an SSZ basic type, so sequences of
/// `Uint256` pack their concatenated 32-byte little-endian encodings as leaf chunks rather than
/// hashing each element as a separate composite node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Uint256(pub [u8; 32]);

/// Hasher interface for 40-byte SSZ Merkle trees.
///
/// Implementations bind both the 80B -> 40B compression function and its matching 65-entry
/// zero-subtree table (`depth` in `0..=64`).
pub trait MerkleHasher40 {
    /// Compress two 40-byte child nodes into one 40-byte parent node.
    fn hash_pair_40(&self, left: &Node40, right: &Node40) -> Node40;

    /// Return the precomputed root of the all-zero binary tree of height `depth` (`0..=64`).
    fn zero_hash_40(&self, depth: usize) -> Node40;

    /// Hash one layer of `nodes` in place, pairing a trailing odd node with `zero`.
    #[inline]
    fn hash_layer_in_place_40(&self, nodes: &mut [Node40], zero: &Node40) {
        layer_in_place_40(self, nodes, zero);
    }
}

/// Default in-place layer hashing for any [`MerkleHasher40`].
pub fn layer_in_place_40<H: MerkleHasher40 + ?Sized>(
    hasher: &H,
    nodes: &mut [Node40],
    zero: &Node40,
) {
    let pairs = nodes.len() / 2;
    let mut k = 0;
    while k < pairs {
        let parent = hasher.hash_pair_40(&nodes[2 * k], &nodes[2 * k + 1]);
        nodes[k] = parent;
        k += 1;
    }
    if nodes.len() % 2 == 1 {
        let parent = hasher.hash_pair_40(&nodes[2 * pairs], zero);
        nodes[pairs] = parent;
    }
}

/// FIPS 202 SHAKE256-320 (`0x1f` domain suffix) 40-byte Merkle hasher.
#[cfg(feature = "shake256-40")]
#[derive(Debug, Clone, Copy, Default)]
pub struct Shake256Hasher40;

#[cfg(feature = "shake256-40")]
impl MerkleHasher40 for Shake256Hasher40 {
    #[inline]
    fn hash_pair_40(&self, left: &Node40, right: &Node40) -> Node40 {
        keccak40::shake256_pair_40(left, right)
    }

    #[inline]
    fn zero_hash_40(&self, depth: usize) -> Node40 {
        ZERO_HASHES_SHAKE256_40[depth]
    }
}

/// Legacy Keccak-320 (512-bit capacity, `0x01` domain suffix) 40-byte Merkle hasher.
#[cfg(feature = "keccak-40")]
#[derive(Debug, Clone, Copy, Default)]
pub struct Keccak40Hasher;

#[cfg(feature = "keccak-40")]
impl MerkleHasher40 for Keccak40Hasher {
    #[inline]
    fn hash_pair_40(&self, left: &Node40, right: &Node40) -> Node40 {
        keccak40::keccak_pair_40(left, right)
    }

    #[inline]
    fn zero_hash_40(&self, depth: usize) -> Node40 {
        ZERO_HASHES_KECCAK_40[depth]
    }
}

/// Lift a 32-byte chunk or mixing word into a 40-byte node by appending 8 zero bytes.
#[inline]
pub fn lift_chunk_32_to_40(chunk32: &[u8; 32]) -> Node40 {
    let mut out = [0u8; 40];
    let mut i = 0;
    while i < 32 {
        out[i] = chunk32[i];
        i += 1;
    }
    out
}

/// Data bytes packed per leaf chunk under `mode`.
#[inline]
pub fn chunk_width_40(mode: PackingMode40) -> usize {
    match mode {
        PackingMode40::Padded32 => 32,
        PackingMode40::Packed40 => 40,
    }
}

/// Number of leaf chunks required for `byte_count` data bytes under `mode`.
#[inline]
pub fn chunks_for_bytes_40(mode: PackingMode40, byte_count: usize) -> usize {
    let w = chunk_width_40(mode);
    byte_count.div_ceil(w)
}

/// Pack raw bytes into 40-byte chunks by taking 32 data bytes per chunk and right-padding
/// with 8 zero bytes. Empty input produces an empty vector.
#[cfg(feature = "alloc")]
pub fn pack_padded32_40(values: &[u8]) -> Vec<Node40> {
    let count = values.len().div_ceil(32);
    let mut chunks = Vec::with_capacity(count);
    let mut idx = 0;
    while idx < count {
        let start = idx * 32;
        let rem = values.len() - start;
        let take = if rem < 32 { rem } else { 32 };
        let mut node = [0u8; 40];
        let mut j = 0;
        while j < take {
            node[j] = values[start + j];
            j += 1;
        }
        chunks.push(node);
        idx += 1;
    }
    chunks
}

/// Pack raw bytes directly into 40-byte chunks, zero-padding only a partial trailing chunk.
/// Empty input produces an empty vector.
#[cfg(feature = "alloc")]
pub fn pack_packed40(values: &[u8]) -> Vec<Node40> {
    let count = values.len().div_ceil(40);
    let mut chunks = Vec::with_capacity(count);
    let mut idx = 0;
    while idx < count {
        let start = idx * 40;
        let rem = values.len() - start;
        let take = if rem < 40 { rem } else { 40 };
        let mut node = [0u8; 40];
        let mut j = 0;
        while j < take {
            node[j] = values[start + j];
            j += 1;
        }
        chunks.push(node);
        idx += 1;
    }
    chunks
}

/// Pack raw bytes into 40-byte leaves according to `mode`.
#[cfg(feature = "alloc")]
pub fn pack_40(mode: PackingMode40, values: &[u8]) -> Vec<Node40> {
    match mode {
        PackingMode40::Padded32 => pack_padded32_40(values),
        PackingMode40::Packed40 => pack_packed40(values),
    }
}

/// Pack a bitfield byte buffer (with `num_bits` valid bits) into 40-byte leaves under `mode`.
#[cfg(feature = "alloc")]
pub fn pack_bits_40(mode: PackingMode40, bits: &[u8], num_bits: usize) -> Vec<Node40> {
    let num_bytes = num_bits.div_ceil(8);
    let eff_len = if num_bytes < bits.len() {
        num_bytes
    } else {
        bits.len()
    };
    pack_40(mode, &bits[..eff_len])
}

/// Depth of the smallest perfect binary tree with capacity for `count` leaves (`0..=64`).
#[inline]
pub fn ceil_log2_40(count: usize) -> usize {
    if count <= 1 {
        0
    } else {
        (64 - ((count - 1) as u64).leading_zeros()) as usize
    }
}

/// Hash the real subtree of one or more nodes in place.
fn real_root_40<H: MerkleHasher40>(hasher: &H, nodes: &mut [Node40], mut level: usize) -> Node40 {
    let mut len = nodes.len();
    while len > 1 {
        let z = hasher.zero_hash_40(level);
        hasher.hash_layer_in_place_40(&mut nodes[..len], &z);
        len = len.div_ceil(2);
        level += 1;
    }
    nodes[0]
}

/// Extend a real subtree root covering `len` leaves up to total tree depth `depth` by hashing
/// with precomputed zero-subtree siblings.
fn virtual_root_40<H: MerkleHasher40>(
    hasher: &H,
    mut root: Node40,
    len: usize,
    depth: usize,
) -> Node40 {
    let mut level = ceil_log2_40(len);
    while level < depth {
        let z = hasher.zero_hash_40(level);
        root = hasher.hash_pair_40(&root, &z);
        level += 1;
    }
    root
}

/// Checked in-place 40-byte Merkleization of `chunks` with optional leaf capacity `limit`.
pub fn merkleize_in_place_40<H: MerkleHasher40>(
    hasher: &H,
    chunks: &mut [Node40],
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    let count = match limit {
        Some(l) => {
            if chunks.len() > l {
                return Err(Merkle40Error::ChunkCountExceedsLimit);
            }
            l
        }
        None => chunks.len(),
    };
    let depth = ceil_log2_40(count);
    if chunks.is_empty() {
        return Ok(hasher.zero_hash_40(depth));
    }
    let len = chunks.len();
    let root = real_root_40(hasher, chunks, 0);
    Ok(virtual_root_40(hasher, root, len, depth))
}

/// Checked 40-byte Merkleization of `chunks` with optional leaf capacity `limit`.
#[cfg(feature = "alloc")]
pub fn merkleize_40<H: MerkleHasher40>(
    hasher: &H,
    chunks: &[Node40],
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    let count = match limit {
        Some(l) => {
            if chunks.len() > l {
                return Err(Merkle40Error::ChunkCountExceedsLimit);
            }
            l
        }
        None => chunks.len(),
    };
    let depth = ceil_log2_40(count);
    if chunks.is_empty() {
        return Ok(hasher.zero_hash_40(depth));
    }
    if chunks.len() == 1 {
        return Ok(virtual_root_40(hasher, chunks[0], 1, depth));
    }
    let mut buf = chunks.to_vec();
    let root = real_root_40(hasher, &mut buf, 0);
    Ok(virtual_root_40(hasher, root, chunks.len(), depth))
}

/// EIP-7916 progressive 40-byte Merkleization over `chunks`.
///
/// Computes `hash(merkleize_40(prefix, Some(n)), progressive(rest, 4*n))` with `n = 1, 4, 16, ...`
/// and terminates an empty suffix with [`ZERO_NODE_40`].
#[cfg(feature = "alloc")]
pub fn merkleize_progressive_40<H: MerkleHasher40>(hasher: &H, chunks: &[Node40]) -> Node40 {
    merkleize_progressive_inner_40(hasher, chunks, 1)
}

#[cfg(feature = "alloc")]
fn merkleize_progressive_inner_40<H: MerkleHasher40>(
    hasher: &H,
    chunks: &[Node40],
    num_leaves: usize,
) -> Node40 {
    if chunks.is_empty() {
        return ZERO_NODE_40;
    }
    let take = if num_leaves < chunks.len() {
        num_leaves
    } else {
        chunks.len()
    };
    let subtree = match merkleize_40(hasher, &chunks[..take], Some(num_leaves)) {
        Ok(r) => r,
        Err(_) => ZERO_NODE_40,
    };
    let rest = if take == chunks.len() {
        ZERO_NODE_40
    } else {
        merkleize_progressive_inner_40(hasher, &chunks[take..], num_leaves * 4)
    };
    hasher.hash_pair_40(&subtree, &rest)
}

/// Encode a `usize` length as a 256-bit little-endian integer right-padded to 40 bytes.
#[inline]
pub fn length_word_40(length: usize) -> Node40 {
    let mut node = [0u8; 40];
    let le = (length as u64).to_le_bytes();
    let mut i = 0;
    while i < 8 {
        node[i] = le[i];
        i += 1;
    }
    node
}

/// Mix a length word into a 40-byte root: `hash_pair_40(root, length_word_40(length))`.
#[inline]
pub fn mix_in_length_40<H: MerkleHasher40>(hasher: &H, root: &Node40, length: usize) -> Node40 {
    let word = length_word_40(length);
    hasher.hash_pair_40(root, &word)
}

/// Encode and validate an EIP-8016 union selector (`1..=127`) as a 40-byte word.
#[inline]
pub fn selector_word_40(selector: u8) -> Result<Node40, Merkle40Error> {
    if selector == 0 || selector > 127 {
        return Err(Merkle40Error::InvalidSelector);
    }
    let mut node = [0u8; 40];
    node[0] = selector;
    Ok(node)
}

/// Mix a validated EIP-8016 union selector (`1..=127`) into a 40-byte root.
#[inline]
pub fn mix_in_selector_40<H: MerkleHasher40>(
    hasher: &H,
    root: &Node40,
    selector: u8,
) -> Result<Node40, Merkle40Error> {
    let word = selector_word_40(selector)?;
    Ok(hasher.hash_pair_40(root, &word))
}

/// Encode and validate an EIP-7495 `active_fields` bitvector as a 40-byte mixing word.
///
/// Rejects empty slices, lengths exceeding 256 bits, and trailing `false` entries.
pub fn active_fields_word_40(active_fields: &[bool]) -> Result<Node40, Merkle40Error> {
    if active_fields.is_empty() || active_fields.len() > 256 {
        return Err(Merkle40Error::InvalidActiveFields);
    }
    if !active_fields[active_fields.len() - 1] {
        return Err(Merkle40Error::InvalidActiveFields);
    }
    let mut node = [0u8; 40];
    let mut i = 0;
    while i < active_fields.len() {
        if active_fields[i] {
            node[i / 8] |= 1u8 << (i % 8);
        }
        i += 1;
    }
    Ok(node)
}

/// Mix a validated EIP-7495 `active_fields` bitvector into a 40-byte root.
pub fn mix_in_active_fields_40<H: MerkleHasher40>(
    hasher: &H,
    root: &Node40,
    active_fields: &[bool],
) -> Result<Node40, Merkle40Error> {
    let word = active_fields_word_40(active_fields)?;
    Ok(hasher.hash_pair_40(root, &word))
}

/// 40-byte SSZ `hash_tree_root` trait.
pub trait HashTreeRoot40 {
    /// Compute the 40-byte SSZ Merkle root under `hasher` and leaf-packing `mode`.
    fn hash_tree_root_40<H: MerkleHasher40>(&self, hasher: &H, mode: PackingMode40) -> Node40;

    /// Whether this type is an SSZ basic type (`bool`, `uintN`).
    ///
    /// `[u8; N]` is a `ByteVector[N]`, never a basic type, for all `N`.
    #[inline]
    fn is_basic_type_40() -> bool {
        false
    }
}

impl HashTreeRoot40 for bool {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        let mut node = [0u8; 40];
        node[0] = if *self { 1 } else { 0 };
        node
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

impl HashTreeRoot40 for u8 {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        let mut node = [0u8; 40];
        node[0] = *self;
        node
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

impl HashTreeRoot40 for u16 {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        let mut node = [0u8; 40];
        let le = self.to_le_bytes();
        node[0] = le[0];
        node[1] = le[1];
        node
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

impl HashTreeRoot40 for u32 {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        let mut node = [0u8; 40];
        let le = self.to_le_bytes();
        let mut i = 0;
        while i < 4 {
            node[i] = le[i];
            i += 1;
        }
        node
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

impl HashTreeRoot40 for u64 {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        let mut node = [0u8; 40];
        let le = self.to_le_bytes();
        let mut i = 0;
        while i < 8 {
            node[i] = le[i];
            i += 1;
        }
        node
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

impl HashTreeRoot40 for u128 {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        let mut node = [0u8; 40];
        let le = self.to_le_bytes();
        let mut i = 0;
        while i < 16 {
            node[i] = le[i];
            i += 1;
        }
        node
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

impl HashTreeRoot40 for Uint256 {
    #[inline]
    fn hash_tree_root_40<H: MerkleHasher40>(&self, _hasher: &H, _mode: PackingMode40) -> Node40 {
        lift_chunk_32_to_40(&self.0)
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        true
    }
}

#[cfg(feature = "alloc")]
impl<const N: usize> HashTreeRoot40 for [u8; N] {
    fn hash_tree_root_40<H: MerkleHasher40>(&self, hasher: &H, mode: PackingMode40) -> Node40 {
        let chunks = pack_40(mode, self);
        match merkleize_40(hasher, &chunks, None) {
            Ok(r) => r,
            Err(_) => ZERO_NODE_40,
        }
    }

    #[inline]
    fn is_basic_type_40() -> bool {
        false
    }
}

/// 40-byte SSZ root of a `ProgressiveByteList` (`ProgressiveList[uint8]`).
#[cfg(feature = "alloc")]
pub fn progressive_byte_list_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    data: &[u8],
) -> Node40 {
    let chunks = pack_40(mode, data);
    let root = merkleize_progressive_40(hasher, &chunks);
    mix_in_length_40(hasher, &root, data.len())
}

/// 40-byte SSZ root of a `ProgressiveList[uint256]`.
#[cfg(feature = "alloc")]
pub fn progressive_uint256_list_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    items: &[Uint256],
) -> Node40 {
    let mut raw = Vec::with_capacity(items.len() * 32);
    let mut i = 0;
    while i < items.len() {
        let mut j = 0;
        while j < 32 {
            raw.push(items[i].0[j]);
            j += 1;
        }
        i += 1;
    }
    let chunks = pack_40(mode, &raw);
    let root = merkleize_progressive_40(hasher, &chunks);
    mix_in_length_40(hasher, &root, items.len())
}

/// 40-byte SSZ root of a `ProgressiveList[ByteVector[32]]` (e.g. `blob_versioned_hashes`).
#[cfg(feature = "alloc")]
pub fn progressive_bytes32_list_root_40<H: MerkleHasher40>(
    hasher: &H,
    items: &[[u8; 32]],
) -> Node40 {
    let mut chunks = Vec::with_capacity(items.len());
    let mut i = 0;
    while i < items.len() {
        chunks.push(lift_chunk_32_to_40(&items[i]));
        i += 1;
    }
    let root = merkleize_progressive_40(hasher, &chunks);
    mix_in_length_40(hasher, &root, items.len())
}

/// 40-byte SSZ root of a bounded `List[ByteVector[32], LIMIT]` (e.g. `Log.topics`).
#[cfg(feature = "alloc")]
pub fn bounded_bytes32_list_root_40<H: MerkleHasher40>(
    hasher: &H,
    items: &[[u8; 32]],
    limit: usize,
) -> Result<Node40, Merkle40Error> {
    if items.len() > limit {
        return Err(Merkle40Error::ChunkCountExceedsLimit);
    }
    let mut chunks = Vec::with_capacity(items.len());
    let mut i = 0;
    while i < items.len() {
        chunks.push(lift_chunk_32_to_40(&items[i]));
        i += 1;
    }
    let root = merkleize_40(hasher, &chunks, Some(limit))?;
    Ok(mix_in_length_40(hasher, &root, items.len()))
}

#[cfg(all(test, feature = "alloc", feature = "shake256-40", feature = "keccak-40"))]
mod tests {
    use super::*;

    #[test]
    fn zero_tables_match_recursive_hash_and_differ_across_primitives() {
        let shake = Shake256Hasher40;
        let kecc = Keccak40Hasher;
        assert_eq!(shake.zero_hash_40(0), ZERO_NODE_40);
        assert_eq!(kecc.zero_hash_40(0), ZERO_NODE_40);
        for d in 1..=64 {
            assert_eq!(
                shake.zero_hash_40(d),
                shake.hash_pair_40(&shake.zero_hash_40(d - 1), &shake.zero_hash_40(d - 1))
            );
            assert_eq!(
                kecc.zero_hash_40(d),
                kecc.hash_pair_40(&kecc.zero_hash_40(d - 1), &kecc.zero_hash_40(d - 1))
            );
            assert_ne!(shake.zero_hash_40(d), kecc.zero_hash_40(d));
        }
    }

    #[test]
    fn pack_modes_differ_at_33_to_40_bytes() {
        let data = [0xab_u8; 36];
        let p32 = pack_40(PackingMode40::Padded32, &data);
        let p40 = pack_40(PackingMode40::Packed40, &data);
        assert_eq!(p32.len(), 2);
        assert_eq!(p40.len(), 1);
        assert_eq!(&p32[0][..32], &[0xab; 32]);
        assert_eq!(&p32[0][32..], &[0u8; 8]);
        assert_eq!(&p32[1][..4], &[0xab; 4]);
        assert_eq!(&p40[0][..36], &[0xab; 36]);
        assert_eq!(&p40[0][36..], &[0u8; 4]);
    }

    #[test]
    fn byte_arrays_are_not_basic_types() {
        assert!(!<[u8; 4]>::is_basic_type_40());
        assert!(!<[u8; 20]>::is_basic_type_40());
        assert!(!<[u8; 32]>::is_basic_type_40());
        assert!(!<[u8; 40]>::is_basic_type_40());
        assert!(Uint256::is_basic_type_40());
        assert!(u64::is_basic_type_40());
        assert!(bool::is_basic_type_40());
    }

    #[test]
    fn selector_and_active_fields_validation() {
        let h = Shake256Hasher40;
        assert_eq!(
            mix_in_selector_40(&h, &ZERO_NODE_40, 0),
            Err(Merkle40Error::InvalidSelector)
        );
        assert_eq!(
            mix_in_selector_40(&h, &ZERO_NODE_40, 128),
            Err(Merkle40Error::InvalidSelector)
        );
        assert!(mix_in_selector_40(&h, &ZERO_NODE_40, 1).is_ok());
        assert!(mix_in_selector_40(&h, &ZERO_NODE_40, 127).is_ok());

        assert_eq!(
            mix_in_active_fields_40(&h, &ZERO_NODE_40, &[]),
            Err(Merkle40Error::InvalidActiveFields)
        );
        assert_eq!(
            mix_in_active_fields_40(&h, &ZERO_NODE_40, &[true, false]),
            Err(Merkle40Error::InvalidActiveFields)
        );
        assert_eq!(
            mix_in_active_fields_40(&h, &ZERO_NODE_40, &[true; 257]),
            Err(Merkle40Error::InvalidActiveFields)
        );
        assert!(mix_in_active_fields_40(&h, &ZERO_NODE_40, &[true, false, true]).is_ok());
    }

    #[test]
    fn merkleize_40_rejects_limit_overflow() {
        let h = Shake256Hasher40;
        let chunks = [ZERO_NODE_40; 3];
        assert_eq!(
            merkleize_40(&h, &chunks, Some(2)),
            Err(Merkle40Error::ChunkCountExceedsLimit)
        );
    }

    #[test]
    fn uint256_vs_bytes32_progressive_lists_differ_under_packed40() {
        let h = Shake256Hasher40;
        let u_items = [Uint256([0x11; 32]), Uint256([0x22; 32])];
        let b_items = [[0x11; 32], [0x22; 32]];
        // Under Padded32 both have identical 32B-padded chunks (2 chunks).
        assert_eq!(
            progressive_uint256_list_root_40(&h, PackingMode40::Padded32, &u_items),
            progressive_bytes32_list_root_40(&h, &b_items)
        );
        // Under Packed40, uint256 packs 64 bytes into 2 chunks of (40 + 24),
        // whereas ByteVector[32] hashes each item as a 40-byte child root (32 + 8 zeros).
        assert_ne!(
            progressive_uint256_list_root_40(&h, PackingMode40::Packed40, &u_items),
            progressive_bytes32_list_root_40(&h, &b_items)
        );
    }
}
