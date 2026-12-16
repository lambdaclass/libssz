//! Deterministic inputs shared by the tests of the 40-byte kernels and trees.

use alloc::vec::Vec;

/// Deterministic pseudo-random 40-byte nodes (SplitMix64).
pub(crate) fn random_nodes(count: usize, seed: u64) -> Vec<[u8; 40]> {
    let mut state = seed;
    let mut next = move || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    (0..count)
        .map(|_| {
            let mut node = [0u8; 40];
            for chunk in node.as_chunks_mut::<8>().0 {
                chunk.copy_from_slice(&next().to_le_bytes());
            }
            node
        })
        .collect()
}

#[test]
fn random_nodes_are_deterministic() {
    assert_eq!(random_nodes(3, 1), random_nodes(3, 1));
    assert_ne!(random_nodes(3, 1), random_nodes(3, 2));
    assert_eq!(random_nodes(5, 1)[..3], random_nodes(3, 1)[..]);
}
