//! The fast paths of the 40-byte Merkleization, with `eip8526-simd` outside the verification
//! examples.
//!
//! Each function here gives the result of the reference code in [`super`], which is compiled in
//! its place otherwise. A tree is hashed in tiles of [`TILE`] leaves: each tile is hashed from the
//! leaves where they are, the chunks or the raw bytes themselves, into a buffer on the stack
//! that stays in the L1 cache, and folded [`TILE_LEVELS`] levels up to eight nodes, so every
//! level of the tile fills whole groups of eight pairs. Only those eight nodes per tile are kept,
//! and the levels above them are hashed in place. The levels and the pairs are those of the
//! reference tree, so the root is the same.
//!
//! A progressive root is hashed window by window (1, 4, 16, ... chunks), each window a tree of
//! its own, so no pair straddles two windows.

use alloc::vec::Vec;

use super::{
    capacity, ceil_div, ceil_log2_40, fold_spine, try_vec_with_capacity, virtual_root, window,
    Basic40, Merkle40Error, Node40, ZERO_HASHES_40, ZERO_NODE_40,
};

/// How the serialized bytes of a sequence split into chunks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Packing {
    /// 40 bytes per chunk: byte vectors and lists, bitfields, and `bool` to `uint64` values.
    Dense,
    /// 32 bytes per chunk, then 8 zero bytes: `uint128` (two per chunk) and `uint256` values.
    Padded32,
}

impl Packing {
    /// Data bytes per chunk.
    #[inline]
    pub(crate) const fn width(self) -> usize {
        match self {
            Packing::Dense => 40,
            Packing::Padded32 => 32,
        }
    }
}

/// The packing of a sequence of `T`: whole values, `40 / size_of(T)` to a chunk, are 40 bytes
/// for the values of at most 8 bytes, and 32 for `uint128` and `uint256`.
#[inline]
pub(crate) fn packing_of<T: Basic40>() -> Packing {
    if T::SIZE <= 8 {
        Packing::Dense
    } else {
        Packing::Padded32
    }
}

/// The serializations of `values`, one after another.
pub(crate) fn basic_bytes<T: Basic40>(values: &[T]) -> Result<Vec<u8>, Merkle40Error> {
    let total = match values.len().checked_mul(T::SIZE) {
        Some(n) => n,
        None => return Err(Merkle40Error::AllocationFailed),
    };
    let mut out = try_vec_with_capacity(total)?;
    out.resize(total, 0);
    for (value, bytes) in values.iter().zip(out.chunks_exact_mut(T::SIZE)) {
        value.write_le(bytes);
    }
    Ok(out)
}

/// Leaves per tile.
const TILE: usize = 128;

/// Levels hashed within a tile: [`TILE`] leaves become eight nodes.
const TILE_LEVELS: usize = 4;

/// Nodes above the tiles kept on the stack; more go to the heap.
const STACK_NODES: usize = 32;

/// The hashing of whole levels: the kernels the CPU runs, or one chosen by a test.
pub(crate) trait Layers {
    /// The parent of two nodes.
    fn hash_pair(&self, left: &Node40, right: &Node40) -> Node40;

    /// One level: `out[k]` is the parent of `nodes[2 * k]` and the node after it, or of a last
    /// node without one and `zero`. The rest of `out` is left as it is.
    fn hash_layer(&self, nodes: &[Node40], out: &mut [Node40], zero: &Node40);

    /// [`Self::hash_layer`] over the start of `nodes` itself.
    fn hash_layer_in_place(&self, nodes: &mut [Node40], zero: &Node40);

    /// `out[k]` is the parent of the chunks `2 * k` and `2 * k + 1` of `bytes` under `packing`,
    /// which holds exactly `out.len()` pairs of whole chunks.
    fn hash_leaf_pairs(&self, packing: Packing, bytes: &[u8], out: &mut [Node40]);
}

/// The kernels this CPU runs, detected at each call.
pub(crate) struct Detected;

impl Layers for Detected {
    #[inline]
    fn hash_pair(&self, left: &Node40, right: &Node40) -> Node40 {
        crate::keccak40_fast::compress(left, right)
    }

    #[inline]
    fn hash_layer(&self, nodes: &[Node40], out: &mut [Node40], zero: &Node40) {
        crate::keccak40_fast::hash_layer(nodes, out, zero)
    }

    #[inline]
    fn hash_layer_in_place(&self, nodes: &mut [Node40], zero: &Node40) {
        crate::keccak40_fast::hash_layer_in_place(nodes, zero)
    }

    #[inline]
    fn hash_leaf_pairs(&self, packing: Packing, bytes: &[u8], out: &mut [Node40]) {
        crate::keccak40_fast::hash_leaf_pairs(packing, bytes, out)
    }
}

/// The leaves of a tree.
trait Leaves {
    /// How many leaves there are.
    fn count(&self) -> usize;

    /// Leaf `i`, as a node.
    fn leaf(&self, i: usize) -> Node40;

    /// Writes the level above the leaves `first..first + count` to `out`: the parent of each
    /// pair, and of an odd last leaf with the zero chunk. Returns `count.div_ceil(2)`.
    ///
    /// `first` is even, and `first + count` at most [`Self::count`].
    fn layer<L: Layers>(&self, layers: &L, first: usize, count: usize, out: &mut [Node40])
        -> usize;
}

/// Leaves that are already nodes.
struct Nodes<'a>(&'a [Node40]);

impl Leaves for Nodes<'_> {
    fn count(&self) -> usize {
        self.0.len()
    }

    fn leaf(&self, i: usize) -> Node40 {
        self.0[i]
    }

    fn layer<L: Layers>(
        &self,
        layers: &L,
        first: usize,
        count: usize,
        out: &mut [Node40],
    ) -> usize {
        layers.hash_layer(&self.0[first..first + count], out, &ZERO_NODE_40);
        count.div_ceil(2)
    }
}

/// Leaves packed from raw bytes, without being built: whole chunks are hashed where they lie in
/// the bytes, and only a partial last chunk is padded on the side.
struct Bytes<'a> {
    packing: Packing,
    data: &'a [u8],
}

impl Leaves for Bytes<'_> {
    fn count(&self) -> usize {
        ceil_div(self.data.len(), self.packing.width())
    }

    fn leaf(&self, i: usize) -> Node40 {
        let width = self.packing.width();
        let start = i * width;
        let end = core::cmp::min(start + width, self.data.len());
        let mut node = ZERO_NODE_40;
        node[..end - start].copy_from_slice(&self.data[start..end]);
        node
    }

    fn layer<L: Layers>(
        &self,
        layers: &L,
        first: usize,
        count: usize,
        out: &mut [Node40],
    ) -> usize {
        let width = self.packing.width();
        let end = first + count;
        // The pairs of whole chunks, hashed from the bytes. What is left is at most two leaves:
        // an odd last one, or a whole one and a partial one.
        let whole = core::cmp::min(end, self.data.len() / width);
        let pairs = whole.saturating_sub(first) / 2;
        layers.hash_leaf_pairs(
            self.packing,
            &self.data[first * width..(first + 2 * pairs) * width],
            &mut out[..pairs],
        );
        let done = first + 2 * pairs;
        if done < end {
            let right = if done + 1 < end {
                self.leaf(done + 1)
            } else {
                ZERO_NODE_40
            };
            out[pairs] = layers.hash_pair(&self.leaf(done), &right);
        }
        count.div_ceil(2)
    }
}

/// The root of the smallest subtree that covers `nodes`, of which there is at least one, `level`
/// levels above the chunks, hashed over `nodes` itself.
fn fold_in_place<L: Layers>(layers: &L, nodes: &mut [Node40], level: usize) -> Node40 {
    let mut len = nodes.len();
    let mut level = level;
    while len > 1 {
        layers.hash_layer_in_place(&mut nodes[..len], &ZERO_HASHES_40[level]);
        len = len.div_ceil(2);
        level += 1;
    }
    nodes[0]
}

/// The root of the smallest subtree that covers `leaves`, of which there is at least one.
fn real_root<L: Layers, V: Leaves>(layers: &L, leaves: &V) -> Result<Node40, Merkle40Error> {
    let n = leaves.count();
    if n == 1 {
        return Ok(leaves.leaf(0));
    }
    if n <= 16 {
        let mut level = [ZERO_NODE_40; 8];
        let len = leaves.layer(layers, 0, n, &mut level);
        return Ok(fold_in_place(layers, &mut level[..len], 1));
    }
    let mut tile = [ZERO_NODE_40; TILE / 2];
    if n <= TILE {
        let len = leaves.layer(layers, 0, n, &mut tile);
        return Ok(fold_in_place(layers, &mut tile[..len], 1));
    }

    // With more than one tile, every level within a tile has more nodes than the tile's part of
    // it, so an odd last node of the last tile is paired with the level's zero node, as in a
    // whole level.
    let upper_len = n.div_ceil(1 << TILE_LEVELS);
    let mut stack = [ZERO_NODE_40; STACK_NODES];
    let mut heap: Vec<Node40>;
    let upper: &mut [Node40] = if upper_len <= STACK_NODES {
        &mut stack[..upper_len]
    } else {
        heap = try_vec_with_capacity(upper_len)?;
        heap.resize(upper_len, ZERO_NODE_40);
        &mut heap
    };
    let mut first = 0;
    let mut filled = 0;
    while first < n {
        let count = core::cmp::min(TILE, n - first);
        let mut len = leaves.layer(layers, first, count, &mut tile);
        let mut level = 1;
        while level < TILE_LEVELS {
            layers.hash_layer_in_place(&mut tile[..len], &ZERO_HASHES_40[level]);
            len = len.div_ceil(2);
            level += 1;
        }
        upper[filled..filled + len].copy_from_slice(&tile[..len]);
        filled += len;
        first += count;
    }
    Ok(fold_in_place(layers, upper, TILE_LEVELS))
}

/// The root of the smallest subtree that covers two or more `chunks`, which are left as they are.
pub(crate) fn nodes_root(chunks: &[Node40]) -> Result<Node40, Merkle40Error> {
    real_root(&Detected, &Nodes(chunks))
}

/// The bounded root of `leaves` with `limit` leaves.
fn bounded<L: Layers, V: Leaves>(
    layers: &L,
    leaves: &V,
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    let len = leaves.count();
    let depth = ceil_log2_40(capacity(len, limit)?);
    if len == 0 {
        return Ok(ZERO_HASHES_40[depth]);
    }
    let root = real_root(layers, leaves)?;
    Ok(virtual_root(root, len, depth))
}

/// The progressive root of the chunks `0..count` that `window_leaves(start, take)` lays out.
fn progressive<L: Layers, V: Leaves>(
    layers: &L,
    count: usize,
    window_leaves: impl Fn(usize, usize) -> V,
) -> Result<Node40, Merkle40Error> {
    // `1 + 4 + ... + 4^32 > 2^64`, so no input has more windows than 33.
    let mut roots = [ZERO_NODE_40; 33];
    let mut windows = 0;
    let mut start = 0;
    while start < count {
        let (size, depth) = window(windows);
        let take = core::cmp::min(size, count - start);
        let root = real_root(layers, &window_leaves(start, take))?;
        roots[windows] = virtual_root(root, take, depth);
        windows += 1;
        start += take;
    }
    Ok(fold_spine(&roots, windows))
}

/// See [`super::merkleize_progressive_40`].
pub(crate) fn progressive_nodes_root(chunks: &[Node40]) -> Result<Node40, Merkle40Error> {
    progressive_nodes_root_with(&Detected, chunks)
}

fn progressive_nodes_root_with<L: Layers>(
    layers: &L,
    chunks: &[Node40],
) -> Result<Node40, Merkle40Error> {
    progressive(layers, chunks.len(), |start, take| {
        Nodes(&chunks[start..start + take])
    })
}

/// The bounded root of the chunks of `data` under `packing`, in a tree of `limit` leaves (the
/// chunks, without one).
pub(crate) fn packed_root(
    data: &[u8],
    packing: Packing,
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    packed_root_with(&Detected, data, packing, limit)
}

fn packed_root_with<L: Layers>(
    layers: &L,
    data: &[u8],
    packing: Packing,
    limit: Option<usize>,
) -> Result<Node40, Merkle40Error> {
    bounded(layers, &Bytes { packing, data }, limit)
}

/// The progressive root of the chunks of `data` under `packing`.
pub(crate) fn packed_progressive_root(
    data: &[u8],
    packing: Packing,
) -> Result<Node40, Merkle40Error> {
    packed_progressive_root_with(&Detected, data, packing)
}

fn packed_progressive_root_with<L: Layers>(
    layers: &L,
    data: &[u8],
    packing: Packing,
) -> Result<Node40, Merkle40Error> {
    let width = packing.width();
    let count = ceil_div(data.len(), width);
    // Each window gets only its own bytes, so a pair can never take a chunk of the next window.
    progressive(layers, count, |start, take| {
        let end = core::cmp::min((start + take) * width, data.len());
        Bytes {
            packing,
            data: &data[start * width..end],
        }
    })
}

#[cfg(test)]
pub(crate) mod tests {
    //! The fast paths against a naive tree written here on the reference compression
    //! [`crate::keccak40::shake256_pair_40`]: every level padded to a power of two, hashed pair by
    //! pair.

    use super::super::{
        merkleize_40, merkleize_basic_40, merkleize_basic_progressive_40, merkleize_bits_40,
        merkleize_bytes_40, merkleize_bytes_progressive_40, merkleize_in_place_40,
        merkleize_progressive_40, Uint256,
    };
    use super::*;
    use crate::keccak40::shake256_pair_40;
    use crate::test_nodes::random_nodes;
    use alloc::vec;

    /// Every count from 0 to 300, the tile edges, and powers of two around them.
    fn counts() -> Vec<usize> {
        let mut counts: Vec<usize> = (0..=300).collect();
        counts.extend([
            383, 384, 385, 511, 512, 513, 1023, 1024, 1025, 2047, 2048, 2049, 4096, 4097, 5461,
            5462, 8193,
        ]);
        counts
    }

    fn hash(l: &Node40, r: &Node40) -> Node40 {
        shake256_pair_40(l, r)
    }

    fn zero(depth: usize) -> Node40 {
        let mut z = ZERO_NODE_40;
        for _ in 0..depth {
            z = hash(&z, &z);
        }
        z
    }

    /// The root of the tree of height `depth` over `leaves`, padded with zero leaves.
    fn naive_root(leaves: &[Node40], depth: usize) -> Node40 {
        if leaves.is_empty() {
            return zero(depth);
        }
        if depth == 0 {
            assert_eq!(leaves.len(), 1);
            return leaves[0];
        }
        let half = 1usize << (depth - 1);
        let (l, r) = leaves.split_at(half.min(leaves.len()));
        hash(&naive_root(l, depth - 1), &naive_root(r, depth - 1))
    }

    fn naive_merkleize(chunks: &[Node40], limit: Option<usize>) -> Result<Node40, Merkle40Error> {
        let count = limit.unwrap_or(chunks.len());
        if chunks.len() > count {
            return Err(Merkle40Error::ChunkCountExceedsLimit);
        }
        Ok(naive_root(chunks, ceil_log2_40(count)))
    }

    fn naive_progressive(chunks: &[Node40], num_leaves: usize) -> Node40 {
        if chunks.is_empty() {
            return ZERO_NODE_40;
        }
        let take = num_leaves.min(chunks.len());
        let subtree = naive_root(&chunks[..take], ceil_log2_40(num_leaves));
        hash(
            &subtree,
            &naive_progressive(&chunks[take..], num_leaves * 4),
        )
    }

    fn naive_pack(data: &[u8], width: usize) -> Vec<Node40> {
        data.chunks(width)
            .map(|c| {
                let mut node = ZERO_NODE_40;
                node[..c.len()].copy_from_slice(c);
                node
            })
            .collect()
    }

    fn random_bytes(len: usize, seed: u64) -> Vec<u8> {
        random_nodes(len.div_ceil(40), seed)
            .concat()
            .into_iter()
            .take(len)
            .collect()
    }

    /// Checks every fast tree of `layers` against the naive one.
    pub(crate) fn check_trees<L: Layers>(layers: &L) {
        let all = random_nodes(8193, 31);
        for count in counts() {
            let chunks = &all[..count];
            for limit in [None, Some(count), Some(2 * count + 3), Some(1 << 20)] {
                assert_eq!(
                    bounded(layers, &Nodes(chunks), limit),
                    naive_merkleize(chunks, limit),
                    "nodes {count} {limit:?}"
                );
            }
            assert_eq!(
                progressive_nodes_root_with(layers, chunks),
                Ok(naive_progressive(chunks, 1)),
                "progressive nodes {count}"
            );
        }
        let bytes = random_bytes(8193 * 40, 32);
        for packing in [Packing::Dense, Packing::Padded32] {
            let width = packing.width();
            for count in counts() {
                let mut lengths = vec![count * width];
                if count > 0 {
                    lengths.extend([count * width - 1, (count - 1) * width + 1]);
                }
                for len in lengths {
                    let data = &bytes[..len];
                    let chunks = naive_pack(data, width);
                    for limit in [None, Some(chunks.len()), Some(1 << 20)] {
                        assert_eq!(
                            packed_root_with(layers, data, packing, limit),
                            naive_merkleize(&chunks, limit),
                            "{packing:?} {len} {limit:?}"
                        );
                    }
                    if !chunks.is_empty() {
                        assert_eq!(
                            packed_root_with(layers, data, packing, Some(chunks.len() - 1)),
                            Err(Merkle40Error::ChunkCountExceedsLimit)
                        );
                    }
                    assert_eq!(
                        packed_progressive_root_with(layers, data, packing),
                        Ok(naive_progressive(&chunks, 1)),
                        "progressive {packing:?} {len}"
                    );
                }
            }
        }
    }

    #[test]
    fn detected_kernels_match_naive_trees() {
        check_trees(&Detected);
    }

    #[test]
    fn public_functions_match_naive_trees() {
        let all = random_nodes(600, 41);
        for count in 0..=300 {
            let chunks = &all[..count];
            for limit in [None, Some(count), Some(4 * count + 1)] {
                let expected = naive_merkleize(chunks, limit);
                assert_eq!(merkleize_40(chunks, limit), expected, "{count}");
                let mut buf = chunks.to_vec();
                assert_eq!(merkleize_in_place_40(&mut buf, limit), expected, "{count}");
            }
            assert_eq!(
                merkleize_progressive_40(chunks),
                Ok(naive_progressive(chunks, 1))
            );
            let data = chunks.concat();
            assert_eq!(
                merkleize_bytes_40(&data, None),
                naive_merkleize(&naive_pack(&data, 40), None)
            );
            assert_eq!(
                merkleize_bytes_progressive_40(&data),
                Ok(naive_progressive(&naive_pack(&data, 40), 1))
            );
            // `uint128` and `uint256` values: 32 bytes and 8 zero bytes to a chunk.
            let wide: Vec<u128> = data
                .as_chunks::<16>()
                .0
                .iter()
                .map(|c| u128::from_le_bytes(*c))
                .collect();
            let padded = naive_pack(&data[..wide.len() * 16], 32);
            assert_eq!(
                merkleize_basic_40(&wide, None),
                naive_merkleize(&padded, None)
            );
            assert_eq!(
                merkleize_basic_progressive_40(&wide),
                Ok(naive_progressive(&padded, 1))
            );
            let words: Vec<Uint256> = data
                .as_chunks::<32>()
                .0
                .iter()
                .map(|c| Uint256(*c))
                .collect();
            let padded = naive_pack(&data[..words.len() * 32], 32);
            assert_eq!(
                merkleize_basic_40(&words, None),
                naive_merkleize(&padded, None)
            );
            // `uint64` values: dense.
            let longs: Vec<u64> = data
                .as_chunks::<8>()
                .0
                .iter()
                .map(|c| u64::from_le_bytes(*c))
                .collect();
            assert_eq!(
                merkleize_basic_progressive_40(&longs),
                Ok(naive_progressive(
                    &naive_pack(&data[..longs.len() * 8], 40),
                    1
                ))
            );
            // Bits past the count never reach a chunk.
            let bits = count * 3;
            let mut raw = data[..bits.div_ceil(8)].to_vec();
            let mut masked = raw.clone();
            if bits % 8 != 0 {
                let last = raw.len() - 1;
                raw[last] |= !((1u8 << (bits % 8)) - 1);
                masked[last] &= (1u8 << (bits % 8)) - 1;
            }
            assert_eq!(
                merkleize_bits_40(&raw, bits, None),
                naive_merkleize(&naive_pack(&masked, 40), None)
            );
        }
    }
}
