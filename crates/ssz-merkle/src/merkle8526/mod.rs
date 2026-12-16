//! EIP-8526 SHAKE256/320 Merkleization: SSZ trees with 40-byte chunks and nodes.
//!
//! [EIP-8526] gives every composite SSZ type an optional `hash` keyword. With
//! `hash=Hasher.shake256_320`, the chunks and nodes of the type's Merkle tree have 40 bytes, and a
//! parent node is the 40-byte SHAKE256 output of its two children. Serialization does not change.
//!
//! The functions of this module are the reference implementation: indexed `while` loops over
//! slices, which Charon and Aeneas translate to Lean. With the `eip8526-simd` feature, outside the
//! verification examples, the same results come from `fast`: the tree is hashed several pairs at
//! a time (AVX-512 or AVX2 on x86-64, NEON with or without the SHA-3 instructions on AArch64), and
//! byte and basic-value roots are hashed straight from the serialized bytes, without building the
//! chunks first.
//!
//! Every function that sizes a buffer or a tree from its input checks the arithmetic and the
//! allocation, and reports a [`Merkle40Error`] instead of panicking or aborting.
//!
//! [EIP-8526]: https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md

use alloc::vec::Vec;

#[cfg(all(eip8526_fast, not(charon)))]
pub(crate) mod fast;
mod gindex;
mod path;
mod proof;
mod schema;
mod types;

pub use crate::keccak40::shake256_pair_40;
pub use gindex::{get_branch_indices, get_helper_indices, gindex_depth_40};
pub use path::{resolve_path_40, verify_path_40, PathStep40, ResolvedPath40, SelectorClaim40};
pub use proof::{
    calculate_merkle_root_40, calculate_multi_merkle_root_40, compute_merkle_multiproof_40,
    compute_merkle_proof_40, verify_merkle_multiproof_40,
    verify_merkle_multiproof_with_selectors_40, verify_merkle_proof_40,
    verify_merkle_proof_with_selectors_40,
};
pub use schema::{Schema40, SszSchema40};
pub use types::{
    list_root_40, progressive_list_root_40, vector_root_40, Basic40, Composite, DenseBasic,
    Element40, HashTreeRoot40, Strategy40, Uint256, WideBasic,
};

include!(concat!(env!("OUT_DIR"), "/zero_hashes_40.rs"));

/// A 40-byte chunk or node of an EIP-8526 SHAKE256/320 Merkle tree.
pub type Node40 = [u8; 40];

/// The all-zero chunk.
pub const ZERO_NODE_40: Node40 = [0u8; 40];

/// The deepest tree a `usize` count of chunks needs: `2^64` leaves.
pub const MAX_DEPTH_40: usize = 64;

/// Bits in one 40-byte chunk.
pub const BITS_PER_CHUNK_40: usize = 320;

/// Why a 40-byte Merkleization, packing or proof was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Merkle40Error {
    /// More chunks than the capacity of the tree.
    ChunkCountExceedsLimit,
    /// More elements than the limit of the list.
    LengthExceedsLimit,
    /// A `CompatibleUnion` selector outside `1..=127` (EIP-8016).
    InvalidSelector,
    /// A `Union` selector outside `0..=127`.
    InvalidUnionSelector,
    /// An `active_fields` configuration that is empty, longer than 256, or ends with `false`
    /// (EIP-7495).
    InvalidActiveFields,
    /// A bitfield buffer shorter than its number of bits needs.
    InvalidEncoding,
    /// A size that overflows `usize`, or an allocation that failed.
    AllocationFailed,
    /// A generalized index of 0, or one deeper than the tree it is used with.
    InvalidGeneralizedIndex,
    /// A branch or a list of helper nodes of the wrong length.
    ProofLengthMismatch,
    /// A multiproof with a different number of leaves and indices.
    LeafCountMismatch,
    /// A multiproof without indices.
    EmptyIndices,
    /// The same generalized index twice in a multiproof.
    DuplicateIndex,
    /// A multiproof with an index and one of its ancestors.
    RelatedIndices,
    /// Leaves and helper nodes that do not reach the root, or a selector claim at a node that the
    /// proof does not authenticate.
    IncompleteProof,
    /// `CompatibleUnion` options that are not compatible with each other (EIP-8016).
    IncompatibleOptions,
    /// An illegal type: a vector or bitvector of length 0, a container without fields, a union
    /// without options or with repeated selectors, or a schema whose parts disagree.
    InvalidDeclaration,
    /// A path step that the type at that point does not have: a field it lacks, an index past its
    /// length, or a step into a basic value.
    InvalidPath,
}

impl core::fmt::Display for Merkle40Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let text = match self {
            Merkle40Error::ChunkCountExceedsLimit => "more chunks than the tree holds",
            Merkle40Error::LengthExceedsLimit => "more elements than the list limit",
            Merkle40Error::InvalidSelector => "compatible union selector outside 1..=127",
            Merkle40Error::InvalidUnionSelector => "union selector outside 0..=127",
            Merkle40Error::InvalidActiveFields => "invalid active_fields configuration",
            Merkle40Error::InvalidEncoding => "bitfield buffer shorter than its bits",
            Merkle40Error::AllocationFailed => "size overflow or allocation failure",
            Merkle40Error::InvalidGeneralizedIndex => "invalid generalized index",
            Merkle40Error::ProofLengthMismatch => "proof of the wrong length",
            Merkle40Error::LeafCountMismatch => "as many leaves as indices are needed",
            Merkle40Error::EmptyIndices => "a multiproof needs at least one index",
            Merkle40Error::DuplicateIndex => "repeated generalized index",
            Merkle40Error::RelatedIndices => "an index and its ancestor in one multiproof",
            Merkle40Error::IncompleteProof => "the proof does not reach the root or the claim",
            Merkle40Error::IncompatibleOptions => "compatible union options are not compatible",
            Merkle40Error::InvalidDeclaration => "illegal type declaration",
            Merkle40Error::InvalidPath => "path step that the type does not have",
        };
        f.write_str(text)
    }
}

#[cfg(feature = "std")]
impl std::error::Error for Merkle40Error {}

/// The SHAKE256/320 hash function of EIP-8526, with its zero subtrees.
///
/// A zero-sized handle: the functions of this module use the same hash.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Shake256_320Hasher;

impl Shake256_320Hasher {
    /// The parent of two nodes: `SHAKE256(left ‖ right)`, 40 bytes.
    #[inline]
    pub fn hash_pair(&self, left: &Node40, right: &Node40) -> Node40 {
        hash_pair(left, right)
    }

    /// The root of the all-zero tree of height `depth`, for `depth` up to [`MAX_DEPTH_40`].
    #[inline]
    pub fn zero_hash(&self, depth: usize) -> Option<Node40> {
        if depth <= MAX_DEPTH_40 {
            Some(ZERO_HASHES_40[depth])
        } else {
            None
        }
    }
}

/// [`shake256_pair_40`], on the fast kernels when they are compiled in.
#[inline]
pub(crate) fn hash_pair(left: &Node40, right: &Node40) -> Node40 {
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        crate::keccak40_fast::compress(left, right)
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        shake256_pair_40(left, right)
    }
}

/// `ceil(n / d)` for `d > 0`, without the `n + d - 1` that can overflow.
#[inline]
pub(crate) fn ceil_div(n: usize, d: usize) -> usize {
    if n.is_multiple_of(d) {
        n / d
    } else {
        n / d + 1
    }
}

/// The height of the smallest perfect tree with room for `count` leaves: 0 for no leaf or one.
///
/// Written with `leading_zeros`, not `next_power_of_two`, which overflows past `2^63`.
#[inline]
pub fn ceil_log2_40(count: usize) -> usize {
    if count <= 1 {
        0
    } else {
        (64 - ((count - 1) as u64).leading_zeros()) as usize
    }
}

/// Chunks of `byte_count` bytes: `ceil(n / 40)`.
#[inline]
pub fn chunk_count_bytes_40(byte_count: usize) -> usize {
    ceil_div(byte_count, 40)
}

/// Chunks of `bit_count` bits: `ceil(n / 320)`.
#[inline]
pub fn chunk_count_bits_40(bit_count: usize) -> usize {
    ceil_div(bit_count, BITS_PER_CHUNK_40)
}

/// Chunks of `count` basic values of type `T`, each chunk holding `40 / size_of(T)` whole values.
#[inline]
pub fn chunk_count_basic_40<T: Basic40>(count: usize) -> usize {
    ceil_div(count, 40 / T::SIZE)
}

/// An empty vector with room for `cap` items, or [`Merkle40Error::AllocationFailed`].
pub(crate) fn try_vec_with_capacity<T>(cap: usize) -> Result<Vec<T>, Merkle40Error> {
    let mut v = Vec::new();
    match v.try_reserve_exact(cap) {
        Ok(()) => Ok(v),
        Err(_) => Err(Merkle40Error::AllocationFailed),
    }
}

/// `count * per_item + extra`, the capacity of a buffer, or [`Merkle40Error::AllocationFailed`]
/// when it overflows `usize`.
pub(crate) fn checked_capacity(
    count: usize,
    per_item: usize,
    extra: usize,
) -> Result<usize, Merkle40Error> {
    match count.checked_mul(per_item) {
        Some(product) => match product.checked_add(extra) {
            Some(total) => Ok(total),
            None => Err(Merkle40Error::AllocationFailed),
        },
        None => Err(Merkle40Error::AllocationFailed),
    }
}

/// A copy of `nodes`, or [`Merkle40Error::AllocationFailed`].
#[cfg(not(all(eip8526_fast, not(charon))))]
fn try_clone_nodes(nodes: &[Node40]) -> Result<Vec<Node40>, Merkle40Error> {
    let mut out = try_vec_with_capacity(nodes.len())?;
    let mut i = 0;
    while i < nodes.len() {
        out.push(nodes[i]);
        i += 1;
    }
    Ok(out)
}

/// One level of a tree, over the start of `nodes`: `nodes[k]` becomes the parent of what
/// `nodes[2 * k]` and `nodes[2 * k + 1]` held, and an odd last node is paired with `zero`.
/// Every node is read before the write that replaces it, since `k <= 2 * k`.
#[cfg(not(all(eip8526_fast, not(charon))))]
fn layer_in_place(nodes: &mut [Node40], zero: &Node40) {
    let pairs = nodes.len() / 2;
    let mut k = 0;
    while k < pairs {
        let parent = shake256_pair_40(&nodes[2 * k], &nodes[2 * k + 1]);
        nodes[k] = parent;
        k += 1;
    }
    if nodes.len() % 2 == 1 {
        let parent = shake256_pair_40(&nodes[2 * pairs], zero);
        nodes[pairs] = parent;
    }
}

/// The root of the smallest subtree that covers `nodes`, of which there is at least one, `level`
/// levels above the chunks. The tree is hashed over `nodes` itself.
pub(crate) fn real_root(nodes: &mut [Node40], level: usize) -> Node40 {
    let mut len = nodes.len();
    let mut level = level;
    while len > 1 {
        let zero = ZERO_HASHES_40[level];
        #[cfg(all(eip8526_fast, not(charon)))]
        crate::keccak40_fast::hash_layer_in_place(&mut nodes[..len], &zero);
        #[cfg(not(all(eip8526_fast, not(charon))))]
        layer_in_place(&mut nodes[..len], &zero);
        len = ceil_div(len, 2);
        level += 1;
    }
    nodes[0]
}

/// The root of the tree of height `depth`, given the `root` of the smallest subtree covering its
/// `len` chunks: every level above that subtree pairs it with a zero subtree.
pub(crate) fn virtual_root(root: Node40, len: usize, depth: usize) -> Node40 {
    let mut root = root;
    let mut level = ceil_log2_40(len);
    while level < depth {
        root = hash_pair(&root, &ZERO_HASHES_40[level]);
        level += 1;
    }
    root
}

/// The number of leaves of the tree of `len` chunks with capacity `limit`: the limit, or the
/// number of chunks without one. [`Merkle40Error::ChunkCountExceedsLimit`] if they do not fit.
#[inline]
pub(crate) fn capacity(len: usize, limit: Option<usize>) -> Result<usize, Merkle40Error> {
    match limit {
        Some(l) => {
            if len > l {
                Err(Merkle40Error::ChunkCountExceedsLimit)
            } else {
                Ok(l)
            }
        }
        None => Ok(len),
    }
}

/// The 40-byte Merkle root of `chunks`, in a tree of `limit` leaves (the chunks, without one),
/// padded with zero chunks. The tree is hashed over `chunks` itself, which needs no other memory;
/// what `chunks` holds afterwards is not specified.
pub fn merkleize_in_place_40(
    chunks: &mut [Node40],
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    let count = capacity(chunks.len(), limit)?;
    let depth = ceil_log2_40(count);
    if chunks.is_empty() {
        return Ok(ZERO_HASHES_40[depth]);
    }
    let len = chunks.len();
    let root = real_root(chunks, 0);
    Ok(virtual_root(root, len, depth))
}

/// The 40-byte Merkle root of `chunks`, in a tree of `limit` leaves (the chunks, without one),
/// padded with zero chunks. `chunks` is left as it is.
pub fn merkleize_40(chunks: &[Node40], limit: Option<usize>) -> Result<Node40, Merkle40Error> {
    let count = capacity(chunks.len(), limit)?;
    bounded_root(chunks, count)
}

/// The root of the tree of `count >= chunks.len()` leaves over `chunks`.
fn bounded_root(chunks: &[Node40], count: usize) -> Result<Node40, Merkle40Error> {
    let depth = ceil_log2_40(count);
    if chunks.is_empty() {
        return Ok(ZERO_HASHES_40[depth]);
    }
    if chunks.len() == 1 {
        return Ok(virtual_root(chunks[0], 1, depth));
    }
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        let root = fast::nodes_root(chunks)?;
        Ok(virtual_root(root, chunks.len(), depth))
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        let mut buf = try_clone_nodes(chunks)?;
        let root = real_root(&mut buf, 0);
        Ok(virtual_root(root, chunks.len(), depth))
    }
}

/// The capacity of window `k` of a progressive tree, `4^k`, and its height `2k`. Past `usize`
/// the capacity saturates: no slice holds that many chunks.
#[inline]
pub(crate) fn window(k: usize) -> (usize, usize) {
    let depth = 2 * k;
    let size = if depth >= usize::BITS as usize {
        usize::MAX
    } else {
        1usize << depth
    };
    (size, depth)
}

/// The EIP-7916 progressive root of `chunks`: the subtrees of 1, 4, 16, ... chunks, each the
/// left child of the node whose right child holds the rest, and a zero chunk after the last.
pub fn merkleize_progressive_40(chunks: &[Node40]) -> Result<Node40, Merkle40Error> {
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        fast::progressive_nodes_root(chunks)
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        // `1 + 4 + ... + 4^32 > 2^64`, so no slice has more windows than 33.
        let mut roots: [Node40; 33] = [ZERO_NODE_40; 33];
        let mut count = 0;
        let mut start = 0;
        while start < chunks.len() {
            let (size, depth) = window(count);
            let rest = chunks.len() - start;
            let take = if rest < size { rest } else { size };
            let mut buf = try_clone_nodes(&chunks[start..start + take])?;
            let root = real_root(&mut buf, 0);
            roots[count] = virtual_root(root, take, depth);
            count += 1;
            start += take;
        }
        Ok(fold_spine(&roots, count))
    }
}

/// The progressive spine over the first `count` window roots: each the left child of the node
/// whose right child holds the next ones, and a zero chunk after the last.
pub(crate) fn fold_spine(roots: &[Node40], count: usize) -> Node40 {
    let mut acc = ZERO_NODE_40;
    let mut i = count;
    while i > 0 {
        i -= 1;
        acc = hash_pair(&roots[i], &acc);
    }
    acc
}

/// `data` split into groups of `width` bytes, each right-padded with zeros to 40 bytes.
pub(crate) fn pack_groups(data: &[u8], width: usize) -> Result<Vec<Node40>, Merkle40Error> {
    let count = ceil_div(data.len(), width);
    let mut chunks = try_vec_with_capacity(count)?;
    let mut idx = 0;
    while idx < count {
        let start = idx * width;
        let rest = data.len() - start;
        let take = if rest < width { rest } else { width };
        let mut node = ZERO_NODE_40;
        let mut j = 0;
        while j < take {
            node[j] = data[start + j];
            j += 1;
        }
        chunks.push(node);
        idx += 1;
    }
    Ok(chunks)
}

/// The chunks of a byte vector or list: 40 bytes each, the last one right-padded with zeros.
pub fn pack_bytes_40(data: &[u8]) -> Result<Vec<Node40>, Merkle40Error> {
    pack_groups(data, 40)
}

/// The chunks of `values` (EIP-8526 `pack`): `40 / size_of(T)` whole values per chunk, serialized
/// and right-padded with zeros. A `uint128` chunk holds two values and a `uint256` chunk one,
/// each followed by 8 zero bytes; no value is split across chunks.
pub fn pack_basic_40<T: Basic40>(values: &[T]) -> Result<Vec<Node40>, Merkle40Error> {
    let per_chunk = 40 / T::SIZE;
    let count = ceil_div(values.len(), per_chunk);
    let mut chunks = try_vec_with_capacity(count)?;
    let mut c = 0;
    while c < count {
        let mut node = ZERO_NODE_40;
        let mut j = 0;
        while j < per_chunk {
            let idx = c * per_chunk + j;
            if idx < values.len() {
                values[idx].write_le(&mut node[j * T::SIZE..(j + 1) * T::SIZE]);
            }
            j += 1;
        }
        chunks.push(node);
        c += 1;
    }
    Ok(chunks)
}

/// The first `ceil(num_bits / 8)` bytes of `bits`, with the bits from `num_bits` on cleared, so
/// that padding bits never reach a chunk. [`Merkle40Error::InvalidEncoding`] if `bits` is
/// shorter.
pub(crate) fn masked_bits(bits: &[u8], num_bits: usize) -> Result<Vec<u8>, Merkle40Error> {
    let num_bytes = ceil_div(num_bits, 8);
    if bits.len() < num_bytes {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let mut masked = try_vec_with_capacity(num_bytes)?;
    let mut i = 0;
    while i < num_bytes {
        masked.push(bits[i]);
        i += 1;
    }
    let rem = num_bits % 8;
    if rem != 0 {
        masked[num_bytes - 1] &= (1u8 << rem) - 1;
    }
    Ok(masked)
}

/// The chunks of a bitfield of `num_bits` bits, packed little-endian in `bits`: 320 bits per
/// chunk. Bits from `num_bits` on are ignored, and no bit yields no chunk.
pub fn pack_bits_40(bits: &[u8], num_bits: usize) -> Result<Vec<Node40>, Merkle40Error> {
    let masked = masked_bits(bits, num_bits)?;
    pack_groups(&masked, 40)
}

/// The root of the chunks of `data`, 40 bytes each, in a tree of `limit` leaves (the chunks,
/// without one): the root [`merkleize_40`] gives for [`pack_bytes_40`].
pub fn merkleize_bytes_40(data: &[u8], limit: Option<usize>) -> Result<Node40, Merkle40Error> {
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        fast::packed_root(data, fast::Packing::Dense, limit)
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        let chunks = pack_bytes_40(data)?;
        merkleize_40(&chunks, limit)
    }
}

/// The progressive root of the chunks of `data`, 40 bytes each, before the length is mixed in:
/// the root [`merkleize_progressive_40`] gives for [`pack_bytes_40`].
pub fn merkleize_bytes_progressive_40(data: &[u8]) -> Result<Node40, Merkle40Error> {
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        fast::packed_progressive_root(data, fast::Packing::Dense)
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        let chunks = pack_bytes_40(data)?;
        merkleize_progressive_40(&chunks)
    }
}

/// The root of [`pack_basic_40`] of `values`, in a tree of `limit` leaves (the chunks, without
/// one).
pub fn merkleize_basic_40<T: Basic40>(
    values: &[T],
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        let bytes = fast::basic_bytes(values)?;
        fast::packed_root(&bytes, fast::packing_of::<T>(), limit)
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        let chunks = pack_basic_40(values)?;
        merkleize_40(&chunks, limit)
    }
}

/// The progressive root of [`pack_basic_40`] of `values`, before the length is mixed in.
pub fn merkleize_basic_progressive_40<T: Basic40>(values: &[T]) -> Result<Node40, Merkle40Error> {
    #[cfg(all(eip8526_fast, not(charon)))]
    {
        let bytes = fast::basic_bytes(values)?;
        fast::packed_progressive_root(&bytes, fast::packing_of::<T>())
    }
    #[cfg(not(all(eip8526_fast, not(charon))))]
    {
        let chunks = pack_basic_40(values)?;
        merkleize_progressive_40(&chunks)
    }
}

/// The root of a bitfield of `num_bits` bits in `bits`, in a tree of `limit` leaves (the chunks,
/// without one): the root [`merkleize_40`] gives for [`pack_bits_40`].
pub fn merkleize_bits_40(
    bits: &[u8],
    num_bits: usize,
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    let masked = masked_bits(bits, num_bits)?;
    merkleize_bytes_40(&masked, limit)
}

/// The progressive root of a bitfield of `num_bits` bits in `bits`, before the length is mixed
/// in.
pub fn merkleize_bits_progressive_40(
    bits: &[u8],
    num_bits: usize,
) -> Result<Node40, Merkle40Error> {
    let masked = masked_bits(bits, num_bits)?;
    merkleize_bytes_progressive_40(&masked)
}

/// A count as a 40-byte mix-in word: its 32-byte little-endian `uint256`, then 8 zero bytes.
#[inline]
pub fn length_word_40(length: usize) -> Node40 {
    let mut node = ZERO_NODE_40;
    let le = (length as u64).to_le_bytes();
    let mut i = 0;
    while i < 8 {
        node[i] = le[i];
        i += 1;
    }
    node
}

/// `hash(root, length_word_40(length))`: the root of a list or a bitlist.
#[inline]
pub fn mix_in_length_40(root: &Node40, length: usize) -> Node40 {
    hash_pair(root, &length_word_40(length))
}

/// A `CompatibleUnion` selector as a mix-in word; selectors outside `1..=127` are refused
/// (EIP-8016).
#[inline]
pub fn selector_word_40(selector: u8) -> Result<Node40, Merkle40Error> {
    if selector == 0 || selector > 127 {
        return Err(Merkle40Error::InvalidSelector);
    }
    let mut node = ZERO_NODE_40;
    node[0] = selector;
    Ok(node)
}

/// `hash(root, selector)` for a `CompatibleUnion` (EIP-8016): selectors `1..=127`.
#[inline]
pub fn mix_in_selector_40(root: &Node40, selector: u8) -> Result<Node40, Merkle40Error> {
    let word = selector_word_40(selector)?;
    Ok(hash_pair(root, &word))
}

/// A `Union` selector as a mix-in word; selectors above 127 are refused.
#[inline]
pub fn union_selector_word_40(selector: u8) -> Result<Node40, Merkle40Error> {
    if selector > 127 {
        return Err(Merkle40Error::InvalidUnionSelector);
    }
    let mut node = ZERO_NODE_40;
    node[0] = selector;
    Ok(node)
}

/// `hash(root, selector)` for an ordinary `Union`: selectors `0..=127`. The root of the `None`
/// option is [`ZERO_NODE_40`].
#[inline]
pub fn mix_in_union_selector_40(root: &Node40, selector: u8) -> Result<Node40, Merkle40Error> {
    let word = union_selector_word_40(selector)?;
    Ok(hash_pair(root, &word))
}

/// An EIP-7495 `active_fields` configuration as a mix-in word: bit `i` of the word is entry `i`.
///
/// Refuses an empty configuration, one of more than 256 entries, and one that ends in `false`:
/// each would hash as another configuration.
pub fn active_fields_word_40(active_fields: &[bool]) -> Result<Node40, Merkle40Error> {
    if active_fields.is_empty() || active_fields.len() > 256 {
        return Err(Merkle40Error::InvalidActiveFields);
    }
    if !active_fields[active_fields.len() - 1] {
        return Err(Merkle40Error::InvalidActiveFields);
    }
    let mut node = ZERO_NODE_40;
    let mut i = 0;
    while i < active_fields.len() {
        if active_fields[i] {
            node[i / 8] |= 1u8 << (i % 8);
        }
        i += 1;
    }
    Ok(node)
}

/// `hash(root, active_fields_word_40(active_fields))`: the root of a progressive container.
pub fn mix_in_active_fields_40(
    root: &Node40,
    active_fields: &[bool],
) -> Result<Node40, Merkle40Error> {
    let word = active_fields_word_40(active_fields)?;
    Ok(hash_pair(root, &word))
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn zero_hashes_chain() {
        assert_eq!(ZERO_HASHES_40[0], ZERO_NODE_40);
        for d in 1..=MAX_DEPTH_40 {
            let z = ZERO_HASHES_40[d - 1];
            assert_eq!(ZERO_HASHES_40[d], shake256_pair_40(&z, &z));
        }
        assert_eq!(Shake256_320Hasher.zero_hash(64), Some(ZERO_HASHES_40[64]));
        assert_eq!(Shake256_320Hasher.zero_hash(65), None);
    }

    #[test]
    fn ceil_log2_has_no_overflow() {
        assert_eq!(ceil_log2_40(0), 0);
        assert_eq!(ceil_log2_40(1), 0);
        assert_eq!(ceil_log2_40(2), 1);
        assert_eq!(ceil_log2_40(5), 3);
        assert_eq!(ceil_log2_40(usize::MAX), usize::BITS as usize);
        assert_eq!(ceil_div(usize::MAX, 40), usize::MAX / 40 + 1);
        assert_eq!(chunk_count_bits_40(usize::MAX), usize::MAX / 320 + 1);
    }

    #[test]
    fn limits_are_checked() {
        let chunks = [ZERO_NODE_40; 3];
        assert_eq!(
            merkleize_40(&chunks, Some(2)),
            Err(Merkle40Error::ChunkCountExceedsLimit)
        );
        let mut buf = chunks;
        assert_eq!(
            merkleize_in_place_40(&mut buf, Some(2)),
            Err(Merkle40Error::ChunkCountExceedsLimit)
        );
        assert_eq!(
            merkleize_bytes_40(&[0u8; 81], Some(2)),
            Err(Merkle40Error::ChunkCountExceedsLimit)
        );
        // A limit of `usize::MAX` chunks is a tree of height `usize::BITS`.
        assert_eq!(
            merkleize_40(&[], Some(usize::MAX)),
            Ok(ZERO_HASHES_40[usize::BITS as usize])
        );
    }

    #[test]
    fn packing_keeps_values_whole() {
        let chunks = pack_basic_40(&[1u128, 2, 3]).unwrap();
        assert_eq!(chunks.len(), 2);
        assert_eq!(&chunks[0][..16], &1u128.to_le_bytes());
        assert_eq!(&chunks[0][16..32], &2u128.to_le_bytes());
        assert_eq!(&chunks[0][32..], &[0u8; 8]);
        assert_eq!(&chunks[1][..16], &3u128.to_le_bytes());
        assert_eq!(&chunks[1][16..], &[0u8; 24]);
        let chunks = pack_basic_40(&[Uint256([7; 32])]).unwrap();
        assert_eq!(
            chunks,
            vec![{
                let mut n = ZERO_NODE_40;
                n[..32].copy_from_slice(&[7; 32]);
                n
            }]
        );
        assert_eq!(pack_basic_40(&[1u64; 6]).unwrap().len(), 2);
        assert_eq!(pack_basic_40(&[1u32; 11]).unwrap().len(), 2);
        assert_eq!(pack_basic_40(&[1u16; 21]).unwrap().len(), 2);
        assert_eq!(pack_basic_40(&[true; 41]).unwrap().len(), 2);
        assert!(pack_basic_40::<u8>(&[]).unwrap().is_empty());
    }

    #[test]
    fn bits_are_masked_and_checked() {
        assert_eq!(pack_bits_40(&[], 1), Err(Merkle40Error::InvalidEncoding));
        assert_eq!(
            pack_bits_40(&[0b0000_0101], 3).unwrap(),
            pack_bits_40(&[0b1111_1101], 3).unwrap()
        );
        assert!(pack_bits_40(&[], 0).unwrap().is_empty());
    }

    #[test]
    fn mix_in_words_are_validated() {
        let r = ZERO_NODE_40;
        assert_eq!(
            mix_in_selector_40(&r, 0),
            Err(Merkle40Error::InvalidSelector)
        );
        assert_eq!(
            mix_in_selector_40(&r, 128),
            Err(Merkle40Error::InvalidSelector)
        );
        assert!(mix_in_selector_40(&r, 1).is_ok() && mix_in_selector_40(&r, 127).is_ok());
        assert!(mix_in_union_selector_40(&r, 0).is_ok());
        assert_eq!(
            mix_in_union_selector_40(&r, 128),
            Err(Merkle40Error::InvalidUnionSelector)
        );
        assert_eq!(
            mix_in_active_fields_40(&r, &[]),
            Err(Merkle40Error::InvalidActiveFields)
        );
        assert_eq!(
            mix_in_active_fields_40(&r, &[true, false]),
            Err(Merkle40Error::InvalidActiveFields)
        );
        assert_eq!(
            mix_in_active_fields_40(&r, &[true; 257]),
            Err(Merkle40Error::InvalidActiveFields)
        );
        assert!(mix_in_active_fields_40(&r, &[true; 256]).is_ok());
        assert_eq!(
            active_fields_word_40(&[true, false, true]).unwrap()[0],
            0b101
        );
        assert_eq!(
            length_word_40(usize::MAX)[..8],
            (usize::MAX as u64).to_le_bytes()
        );
    }

    #[test]
    fn allocation_failures_are_reported() {
        assert_eq!(
            try_vec_with_capacity::<Node40>(usize::MAX),
            Err(Merkle40Error::AllocationFailed)
        );
        // More than `isize::MAX` bytes: refused before any allocation is attempted.
        assert_eq!(
            try_vec_with_capacity::<u64>(usize::MAX / 8 + 1),
            Err(Merkle40Error::AllocationFailed)
        );
        assert_eq!(
            checked_capacity(usize::MAX, 2, 0),
            Err(Merkle40Error::AllocationFailed)
        );
        assert_eq!(
            checked_capacity(usize::MAX / 2, 2, 2),
            Err(Merkle40Error::AllocationFailed)
        );
        assert_eq!(checked_capacity(3, 64, 5), Ok(197));
    }
}
