//! Which SHA-256 kernel hashes a level of the tree on x86-64, and how the vector kernels read
//! and write nodes.
//!
//! | The CPU has | Groups | What is left |
//! |---|---|---|
//! | AVX-512 and the SHA extensions | [`avx512`], from 9 pairs on | [`shani`] |
//! | the SHA extensions | none | [`shani`] |
//! | AVX-512 | [`avx512`], from 2 pairs on | one pair, `sha2` |
//! | AVX2 | [`avx2`], from 2 pairs on | one pair, `sha2` |
//! | none of them | none | `sha2` |
//!
//! [`hash_layer`] takes what the CPU has as an argument, so that the proof covers every row of
//! the table, and so that the tests can run the rows below the one of the CPU they are on.

use core::arch::x86_64::{__m128i, _mm_loadu_si128, _mm_storeu_si128};
use std::sync::OnceLock;

use crate::shani::{sibling, source};
use crate::{avx2, avx512, shani, Node, Sha256Hasher};

/// The initial hash value of FIPS 180-4 §5.3.3, `a` to `d`.
pub(crate) const INITIAL_ABCD: [u32; 4] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a];

/// The initial hash value of FIPS 180-4 §5.3.3, `e` to `h`.
pub(crate) const INITIAL_EFGH: [u32; 4] = [0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// The fewest pairs worth an AVX-512 group when the SHA extensions could hash them. A group
/// costs the same however many of its lanes are used: on an AMD Zen 5, about 225 ns, against
/// 26 to 28 ns a pair for `shani`.
const AVX512_MIN_WITH_SHA: usize = 9;

/// The fewest pairs worth a group when the `sha2` crate would hash them one by one, without
/// any SHA instruction: about 315 ns each.
const MIN_WITHOUT_SHA: usize = 2;

/// Sixteen bytes as a vector, the first in the low byte.
///
/// Trusted: the proofs take this for granted. The array is exactly what is read, and
/// `_mm_loadu_si128` has no alignment requirement.
#[inline]
pub(crate) fn load_bytes(bytes: &[u8; 16]) -> __m128i {
    // SAFETY: the sixteen bytes read are those of `bytes`, at any alignment, and SSE2 is part
    // of x86-64.
    unsafe { _mm_loadu_si128(bytes.as_ptr().cast()) }
}

/// The sixteen bytes of a vector, the low byte first.
///
/// Trusted, like [`load_bytes`].
#[inline]
pub(crate) fn store_bytes(v: __m128i) -> [u8; 16] {
    let mut bytes = [0u8; 16];
    // SAFETY: the sixteen bytes written are those of `bytes`, at any alignment, and SSE2 is
    // part of x86-64.
    unsafe { _mm_storeu_si128(bytes.as_mut_ptr().cast(), v) };
    bytes
}

/// Node `i` of `nodes`, or `zero_hash` when there are not that many.
#[inline]
pub(crate) fn node_at<'a>(nodes: &'a [Node], i: usize, zero_hash: &'a Node) -> &'a Node {
    if i < nodes.len() {
        &nodes[i]
    } else {
        zero_hash
    }
}

/// The first sixteen bytes of the node (`half` 0) or the last (`half` 1).
#[inline]
pub(crate) fn half_of(node: &Node, half: usize) -> __m128i {
    load_bytes(&node.as_chunks::<16>().0[half])
}

/// A node from its two halves.
#[inline]
pub(crate) fn node(first: __m128i, last: __m128i) -> Node {
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&store_bytes(first));
    out[16..].copy_from_slice(&store_bytes(last));
    out
}

/// What the CPU has, as far as the kernels care. Outside the tests only [`Cpu::detect`] makes
/// one, so a field that is true means that the CPU runs that kernel.
pub(crate) struct Cpu {
    /// Every feature of `shani.rs`.
    sha: bool,
    /// Every feature of `avx2.rs`.
    avx2: bool,
    /// Every feature of `avx512.rs`.
    avx512: bool,
}

impl Cpu {
    /// Whether it has every feature of `shani.rs`.
    #[inline]
    pub(crate) fn has_sha(&self) -> bool {
        self.sha
    }

    /// What this CPU has. Kept after the first call: asking the standard library for the seven
    /// features at every level is 5% of hashing a single pair.
    #[inline]
    pub(crate) fn detect() -> &'static Self {
        static CPU: OnceLock<Cpu> = OnceLock::new();
        CPU.get_or_init(|| Cpu {
            sha: shani::available(),
            avx2: is_x86_feature_detected!("avx2"),
            avx512: is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw"),
        })
    }
}

/// The kernel that hashes a level in groups.
#[cfg_attr(test, derive(Debug, PartialEq))]
enum Groups {
    None,
    Avx2,
    Avx512,
}

/// The kernel that hashes the groups, and the fewest pairs worth one.
#[inline]
fn choose_groups(cpu: &Cpu) -> (Groups, usize) {
    if cpu.avx512 {
        if cpu.sha {
            (Groups::Avx512, AVX512_MIN_WITH_SHA)
        } else {
            (Groups::Avx512, MIN_WITHOUT_SHA)
        }
    } else if cpu.avx2 && !cpu.sha {
        (Groups::Avx2, MIN_WITHOUT_SHA)
    } else {
        (Groups::None, MIN_WITHOUT_SHA)
    }
}

/// The parents from `k` on, one at a time.
fn one_by_one<H: Sha256Hasher>(
    plain: &H,
    below: &[Node],
    level: &mut [Node],
    in_place: bool,
    zero_hash: &Node,
    k: usize,
) {
    let len = source(in_place, below, level).len();
    let total = len / 2 + len % 2;
    let mut k = k;
    while k < total {
        let nodes = source(in_place, below, level);
        let parent = plain.hash_pair(&nodes[2 * k], sibling(nodes, k, zero_hash));
        level[k] = parent;
        k += 1;
    }
}

/// One level of a Merkle tree, as [`shani::hash_layer`] writes it, with the kernels of the CPU.
/// `plain` hashes what no kernel does.
///
/// # Panics
///
/// If `level` is shorter than what is written.
#[inline]
pub(crate) fn hash_layer<H: Sha256Hasher>(
    plain: &H,
    cpu: &Cpu,
    below: &[Node],
    level: &mut [Node],
    in_place: bool,
    zero_hash: &Node,
) {
    if source(in_place, below, level).len() == 2 && cpu.sha {
        // SAFETY: `cpu` says that the CPU has every feature the kernel enables.
        unsafe { shani::hash_one(below, level, in_place) }
    } else {
        hash_any_layer(plain, cpu, below, level, in_place, zero_hash)
    }
}

/// [`hash_layer`] for any number of nodes. Kept out of it because of the registers it saves and
/// restores: with the other steps on the way to the kernel, a tenth of the time of one pair.
#[inline(never)]
fn hash_any_layer<H: Sha256Hasher>(
    plain: &H,
    cpu: &Cpu,
    below: &[Node],
    level: &mut [Node],
    in_place: bool,
    zero_hash: &Node,
) {
    let len = source(in_place, below, level).len();
    let (groups, min) = choose_groups(cpu);
    // The kernels would find by themselves that there is no group, but entering one costs
    // about 4 ns, an eighth of what a single pair does.
    let k = if len / 2 + len % 2 < min {
        0
    } else {
        match groups {
            Groups::None => 0,
            // SAFETY: `cpu` says that the CPU has every feature the kernel enables.
            Groups::Avx2 => unsafe { avx2::hash_layer(below, level, in_place, zero_hash, min) },
            // SAFETY: as above.
            Groups::Avx512 => unsafe { avx512::hash_layer(below, level, in_place, zero_hash, min) },
        }
    };
    if cpu.sha {
        // SAFETY: as above.
        unsafe { shani::hash_layer(below, level, in_place, zero_hash, k) }
    } else {
        one_by_one(plain, below, level, in_place, zero_hash, k)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Plain, Sha2Hasher, ZERO_HASHES};

    const ZERO_HASH: Node = ZERO_HASHES[5];

    /// The kernels that must run here, from `LIBSSZ_REQUIRE_KERNELS` (`sha,avx2,avx512`). The
    /// tests below only run what the CPU has: without this, a run where it has nothing passes.
    #[test]
    fn required_kernels_are_present() {
        let cpu = Cpu::detect();
        let required = std::env::var("LIBSSZ_REQUIRE_KERNELS").unwrap_or_default();
        for name in required.split(',').filter(|name| !name.is_empty()) {
            let present = match name {
                "sha" => cpu.sha,
                "avx2" => cpu.avx2,
                "avx512" => cpu.avx512,
                _ => panic!("LIBSSZ_REQUIRE_KERNELS: there is no kernel {name}"),
            };
            assert!(present, "this CPU does not run the {name} kernel");
        }
    }

    /// This CPU, and every one that has only some of its features.
    fn cpus() -> Vec<Cpu> {
        let have = Cpu::detect();
        let mut out = Vec::new();
        for bits in 0..8 {
            let (sha, avx2, avx512) = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
            if (!sha || have.sha) && (!avx2 || have.avx2) && (!avx512 || have.avx512) {
                out.push(Cpu { sha, avx2, avx512 });
            }
        }
        out
    }

    fn name(cpu: &Cpu) -> String {
        format!("sha {}, avx2 {}, avx512 {}", cpu.sha, cpu.avx2, cpu.avx512)
    }

    /// `count` pseudo-random bytes.
    fn bytes(count: usize, mut seed: u64) -> Vec<u8> {
        let mut out = Vec::with_capacity(count + 8);
        while out.len() < count {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            out.extend_from_slice(&seed.to_le_bytes());
        }
        out.truncate(count);
        out
    }

    fn nodes(count: usize, seed: u64) -> Vec<Node> {
        bytes(32 * count, seed).as_chunks::<32>().0.to_vec()
    }

    /// The level that the `sha2` crate gives, one pair at a time.
    fn level_of(nodes: &[Node]) -> Vec<Node> {
        let mut out = Vec::new();
        for pair in nodes.chunks(2) {
            out.push(Plain.hash_pair(&pair[0], pair.get(1).unwrap_or(&ZERO_HASH)));
        }
        out
    }

    #[test]
    fn the_groups_are_the_ones_of_the_table() {
        let groups = |sha, avx2, avx512| choose_groups(&Cpu { sha, avx2, avx512 });
        for avx2 in [false, true] {
            assert_eq!(groups(true, avx2, true), (Groups::Avx512, 9));
            assert_eq!(groups(true, avx2, false).0, Groups::None);
            assert_eq!(groups(false, avx2, true), (Groups::Avx512, 2));
        }
        assert_eq!(groups(false, true, false), (Groups::Avx2, 2));
        assert_eq!(groups(false, false, false).0, Groups::None);
    }

    /// Each kernel writes exactly the groups it is asked for.
    #[test]
    fn a_kernel_stops_at_the_fewest_pairs() {
        let cpu = Cpu::detect();
        let expected = |total: usize, lanes: usize, min: usize| {
            let left = total % lanes;
            total - if left < min { left } else { 0 }
        };
        let totals = if cfg!(miri) { 9..12 } else { 0..40 };
        for total in totals {
            let all = nodes(2 * total, 7);
            let want = level_of(&all);
            for min in [1, 2, 8, 9] {
                let mut out = vec![[0xaa; 32]; total];
                if cpu.avx512 {
                    let k = unsafe { avx512::hash_layer(&all, &mut out, false, &ZERO_HASH, min) };
                    assert_eq!(k, expected(total, 16, min));
                    assert_eq!(out[..k], want[..k]);
                    assert!(out[k..].iter().all(|node| *node == [0xaa; 32]));
                }
                let min = min.min(8);
                let mut out = vec![[0xaa; 32]; total];
                if cpu.avx2 {
                    let k = unsafe { avx2::hash_layer(&all, &mut out, false, &ZERO_HASH, min) };
                    assert_eq!(k, expected(total, 8, min));
                    assert_eq!(out[..k], want[..k]);
                    assert!(out[k..].iter().all(|node| *node == [0xaa; 32]));
                }
            }
        }
    }

    /// 0 to 100 pairs, with and without a last node alone, on every row of the table that this
    /// CPU can run, into another buffer and in place.
    #[test]
    fn every_kernel_is_the_plain_level() {
        let lens: Vec<usize> = if cfg!(miri) {
            vec![0, 1, 3, 21, 33]
        } else {
            (0..=201).collect()
        };
        let all = nodes(201, 0xdead_beef_cafe_f00d);
        for cpu in cpus() {
            for &len in &lens {
                let want = level_of(&all[..len]);
                for spare in [0, 3] {
                    let mut got = vec![[0xaa; 32]; want.len() + spare];
                    hash_layer(&Plain, &cpu, &all[..len], &mut got, false, &ZERO_HASH);
                    assert_eq!(got[..want.len()], want, "{len} nodes, {}", name(&cpu));
                    assert!(got[want.len()..].iter().all(|node| *node == [0xaa; 32]));
                }
                let mut got = all[..len].to_vec();
                hash_layer(&Plain, &cpu, &[], &mut got, true, &ZERO_HASH);
                assert_eq!(got[..want.len()], want, "{len} in place, {}", name(&cpu));
                assert_eq!(got[want.len()..], all[want.len()..len]);
            }
        }
    }

    /// Each byte value, and a lone set or clear bit, at each position of the block, in every
    /// lane.
    #[test]
    fn edge_blocks_in_every_lane() {
        let mut all = Vec::new();
        for at in (0..64).step_by(if cfg!(miri) { 21 } else { 1 }) {
            for (rest, byte) in [(0u8, 0x80u8), (0, 0x01), (0xff, 0), (0xff, 0x7f)] {
                let mut block = [rest; 64];
                block[at] = byte;
                all.extend_from_slice(block.as_chunks::<32>().0);
            }
        }
        // Moving the blocks one pair on each time puts every block in every lane.
        for cpu in cpus() {
            for first in 0..if cfg!(miri) { 1 } else { 16 } {
                let below = &all[2 * first..];
                let mut got = vec![[0u8; 32]; below.len() / 2];
                hash_layer(&Plain, &cpu, below, &mut got, false, &ZERO_HASH);
                assert_eq!(got, level_of(below), "{}", name(&cpu));
            }
        }
    }

    /// The nodes and the level at each of the 64 offsets of a cache line, with the bytes
    /// around the level checked.
    #[test]
    fn every_alignment() {
        const LEN: usize = 37;
        let offsets: Vec<usize> = if cfg!(miri) {
            vec![0, 1, 17, 63]
        } else {
            (0..64).collect()
        };
        for cpu in cpus() {
            for &offset in &offsets {
                let input = bytes(offset + 32 * LEN, 3);
                let below = input[offset..].as_chunks::<32>().0;
                let want = level_of(below);
                let size = 32 * want.len();
                let mut buffer = vec![0xaa; offset + size + 64];
                let level = buffer[offset..offset + size].as_chunks_mut::<32>().0;
                hash_layer(&Plain, &cpu, below, level, false, &ZERO_HASH);
                assert_eq!(buffer[offset..offset + size], *want.as_flattened());
                assert!(buffer[..offset].iter().all(|byte| *byte == 0xaa));
                assert!(buffer[offset + size..].iter().all(|byte| *byte == 0xaa));
            }
        }
    }

    #[test]
    fn a_short_level_panics() {
        for cpu in cpus() {
            for (len, room) in [(1, 0), (7, 3), (32, 15), (33, 16), (64, 31)] {
                let run = || {
                    let mut out = vec![[0u8; 32]; room];
                    hash_layer(&Plain, &cpu, &nodes(len, 1), &mut out, false, &ZERO_HASH);
                };
                assert!(
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).is_err(),
                    "{len} nodes, room for {room}, {}",
                    name(&cpu)
                );
            }
        }
    }

    #[test]
    fn the_two_memory_accesses_at_every_alignment() {
        let all = bytes(80, 11);
        for offset in 0..64 {
            let mut sixteen = [0u8; 16];
            sixteen.copy_from_slice(&all[offset..offset + 16]);
            // The array itself at the offset, not a copy of it.
            let there = &all[offset..].as_chunks::<16>().0[0];
            assert_eq!(store_bytes(load_bytes(there)), sixteen);
        }
    }

    #[test]
    fn sha2_hasher_agrees_on_whole_trees() {
        let all = nodes(if cfg!(miri) { 9 } else { 1100 }, 5);
        for len in [2, 3, 9, 21, 22, 23, 31, 32, 33, 63, 64, 65, 500, 1100] {
            let chunks = &all[..len.min(all.len())];
            assert_eq!(
                crate::merkleize(&Sha2Hasher, chunks, None),
                crate::merkleize(&Plain, chunks, None)
            );
        }
    }
}
