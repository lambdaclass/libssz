//! 40-byte Merkle proofs and multiproofs, and their construction over a tree of chunks.
//!
//! Leaves, branch nodes and roots are [`Node40`]s, so a node of another width cannot be passed.
//! A branch has exactly the depth of its index, and a multiproof exactly the helper nodes of
//! [`get_helper_indices`], or it is refused before anything is hashed.
//!
//! Indices are `u64` generalized indices, which name the nodes at depths 0 to 63: a tree of up
//! to `2^63` leaves is covered entirely. In a tree of height 64 (a limit above `2^63` chunks),
//! every node down to depth 63 has a proof, but its leaves have no index.
//!
//! A proof of a value inside a `Union` or a `CompatibleUnion` says nothing about which option
//! the union holds unless its selector is checked too: the options share the same indices
//! (EIP-8016). The `_with_selectors` verifiers check [`SelectorClaim40`]s, which
//! [`super::resolve_path_40`] collects, against the nodes that the proof authenticates.

use alloc::vec::Vec;

use super::gindex::{check_indices, path_node_count, MAX_GINDEX_DEPTH_40};
use super::{
    capacity, ceil_log2_40, checked_capacity, get_branch_indices, get_helper_indices,
    gindex_depth_40, hash_pair, real_root, selector_word_40, try_vec_with_capacity,
    union_selector_word_40, virtual_root, Merkle40Error, Node40, SelectorClaim40, MAX_DEPTH_40,
    ZERO_HASHES_40, ZERO_NODE_40,
};

/// The root that `leaf` at `index` and its branch `proof` (siblings from the bottom) rebuild.
/// The branch must have the depth of `index`: none for the root `1`.
pub fn calculate_merkle_root_40(
    leaf: &Node40,
    proof: &[Node40],
    index: u64,
) -> Result<Node40, Merkle40Error> {
    let depth = gindex_depth_40(index)?;
    if proof.len() != depth {
        return Err(Merkle40Error::ProofLengthMismatch);
    }
    let mut node = *leaf;
    let mut i = 0;
    while i < depth {
        if (index >> i) & 1 == 1 {
            node = hash_pair(&proof[i], &node);
        } else {
            node = hash_pair(&node, &proof[i]);
        }
        i += 1;
    }
    Ok(node)
}

/// Whether `leaf` at `index` and its branch `proof` rebuild `root`. An invalid index or a branch
/// of the wrong length is an error, not `false`.
pub fn verify_merkle_proof_40(
    leaf: &Node40,
    proof: &[Node40],
    index: u64,
    root: &Node40,
) -> Result<bool, Merkle40Error> {
    Ok(calculate_merkle_root_40(leaf, proof, index)? == *root)
}

/// The position of `index` in the sorted `keys`.
fn find(keys: &[u64], index: u64) -> Option<usize> {
    keys.binary_search(&index).ok()
}

/// Every node that `leaves` at `indices` and the helper nodes `proof` determine: the leaves, the
/// helpers, and the ancestors of the leaves, which they rebuild. The indices come sorted, and
/// the node of `keys[i]` is `nodes[i]`.
fn multiproof_nodes(
    leaves: &[Node40],
    proof: &[Node40],
    indices: &[u64],
) -> Result<(Vec<u64>, Vec<Node40>), Merkle40Error> {
    if leaves.len() != indices.len() {
        return Err(Merkle40Error::LeafCountMismatch);
    }
    let helpers = get_helper_indices(indices)?;
    if proof.len() != helpers.len() {
        return Err(Merkle40Error::ProofLengthMismatch);
    }
    // Each index, its ancestors, and the helpers; the root is an ancestor of every other index.
    let ancestors = path_node_count(indices)?;
    let total = checked_capacity(1, ancestors, indices.len())?;
    let total = checked_capacity(1, total, helpers.len())?;
    let mut keys = try_vec_with_capacity(total)?;
    let mut i = 0;
    while i < indices.len() {
        let mut node = indices[i];
        while node >= 1 {
            keys.push(node);
            node >>= 1;
        }
        i += 1;
    }
    keys.extend_from_slice(&helpers);
    keys.sort_unstable();
    keys.dedup();
    let mut nodes: Vec<Option<Node40>> = try_vec_with_capacity(keys.len())?;
    nodes.resize(keys.len(), None);
    let mut i = 0;
    while i < indices.len() {
        if let Some(position) = find(&keys, indices[i]) {
            nodes[position] = Some(leaves[i]);
        }
        i += 1;
    }
    let mut i = 0;
    while i < helpers.len() {
        if let Some(position) = find(&keys, helpers[i]) {
            nodes[position] = Some(proof[i]);
        }
        i += 1;
    }
    // From the highest index down, so that both children of an ancestor, which have higher
    // indices, are known before it: each is a leaf, a helper, or an ancestor already rebuilt.
    let mut position = keys.len();
    while position > 0 {
        position -= 1;
        if nodes[position].is_some() {
            continue;
        }
        let key = keys[position];
        let left = match key.checked_mul(2) {
            Some(left) => left,
            None => return Err(Merkle40Error::IncompleteProof),
        };
        let pair = match (find(&keys, left), find(&keys, left | 1)) {
            (Some(l), Some(r)) => (nodes[l], nodes[r]),
            _ => return Err(Merkle40Error::IncompleteProof),
        };
        match pair {
            (Some(l), Some(r)) => nodes[position] = Some(hash_pair(&l, &r)),
            _ => return Err(Merkle40Error::IncompleteProof),
        }
    }
    let mut out = try_vec_with_capacity(nodes.len())?;
    let mut i = 0;
    while i < nodes.len() {
        match nodes[i] {
            Some(node) => out.push(node),
            None => return Err(Merkle40Error::IncompleteProof),
        }
        i += 1;
    }
    Ok((keys, out))
}

/// The root that `leaves` at `indices` and the helper nodes `proof` rebuild. `proof` holds the
/// nodes of [`get_helper_indices`] of `indices`, in that order. `[1]` is the root itself, with no
/// helper.
pub fn calculate_multi_merkle_root_40(
    leaves: &[Node40],
    proof: &[Node40],
    indices: &[u64],
) -> Result<Node40, Merkle40Error> {
    let (keys, nodes) = multiproof_nodes(leaves, proof, indices)?;
    match find(&keys, 1) {
        Some(position) => Ok(nodes[position]),
        None => Err(Merkle40Error::IncompleteProof),
    }
}

/// Whether `leaves` at `indices` and the helper nodes `proof` rebuild `root`. Invalid indices or a
/// proof of the wrong length is an error, not `false`.
pub fn verify_merkle_multiproof_40(
    leaves: &[Node40],
    proof: &[Node40],
    indices: &[u64],
    root: &Node40,
) -> Result<bool, Merkle40Error> {
    Ok(calculate_multi_merkle_root_40(leaves, proof, indices)? == *root)
}

/// The 40-byte word that `claim` expects at its node: a `Union` selector (`0..=127`) when it
/// allows 0, a `CompatibleUnion` selector (`1..=127`) otherwise.
fn claim_word(claim: &SelectorClaim40) -> Result<Node40, Merkle40Error> {
    if claim.allow_zero {
        union_selector_word_40(claim.selector)
    } else {
        selector_word_40(claim.selector)
    }
}

/// Where a branch of `index`, of depth `depth`, authenticates the node `claim`: on the path
/// `levels` above the leaf, or as the sibling `proof[levels]`.
#[derive(Clone, Copy)]
enum Authenticated {
    OnPath(usize),
    Sibling(usize),
}

/// The node of the branch of `index` that is the node `claim`, or
/// [`Merkle40Error::IncompleteProof`] when the branch does not authenticate it.
fn branch_node(index: u64, depth: usize, claim: u64) -> Result<Authenticated, Merkle40Error> {
    let claim_depth = gindex_depth_40(claim)?;
    if claim_depth > depth {
        return Err(Merkle40Error::IncompleteProof);
    }
    let levels = depth - claim_depth;
    let ancestor = index >> levels;
    if ancestor == claim {
        Ok(Authenticated::OnPath(levels))
    } else if claim_depth >= 1 && ancestor ^ 1 == claim {
        Ok(Authenticated::Sibling(levels))
    } else {
        Err(Merkle40Error::IncompleteProof)
    }
}

/// Whether `leaf` at `index` and its branch `proof` rebuild `root`, and every claim in
/// `selectors` holds: the node at `claim.index`, a sibling or a node on the path, is the 40-byte
/// selector word of `claim.selector`.
///
/// A claim at a node the branch does not authenticate, or with a selector outside its range, is
/// an error, as are an invalid index and a branch of the wrong length; a root or a selector that
/// differs is `false`.
pub fn verify_merkle_proof_with_selectors_40(
    leaf: &Node40,
    proof: &[Node40],
    index: u64,
    root: &Node40,
    selectors: &[SelectorClaim40],
) -> Result<bool, Merkle40Error> {
    let depth = gindex_depth_40(index)?;
    if proof.len() != depth {
        return Err(Merkle40Error::ProofLengthMismatch);
    }
    let mut i = 0;
    while i < selectors.len() {
        claim_word(&selectors[i])?;
        branch_node(index, depth, selectors[i].index)?;
        i += 1;
    }
    // `path[d]` is the node `d` levels above the leaf; a `u64` index is at most 63 deep.
    let mut path = [ZERO_NODE_40; MAX_GINDEX_DEPTH_40 + 1];
    path[0] = *leaf;
    let mut d = 0;
    while d < depth {
        path[d + 1] = if (index >> d) & 1 == 1 {
            hash_pair(&proof[d], &path[d])
        } else {
            hash_pair(&path[d], &proof[d])
        };
        d += 1;
    }
    if path[depth] != *root {
        return Ok(false);
    }
    let mut i = 0;
    while i < selectors.len() {
        let node = match branch_node(index, depth, selectors[i].index)? {
            Authenticated::OnPath(levels) => path[levels],
            Authenticated::Sibling(levels) => proof[levels],
        };
        if node != claim_word(&selectors[i])? {
            return Ok(false);
        }
        i += 1;
    }
    Ok(true)
}

/// Whether `leaves` at `indices` and the helper nodes `proof` rebuild `root`, and every claim in
/// `selectors` holds: the node at `claim.index`, a leaf, a helper or a node they rebuild, is the
/// 40-byte selector word of `claim.selector`.
///
/// A claim at a node the multiproof does not determine, or with a selector outside its range, is
/// an error, as are invalid indices and a proof of the wrong length; a root or a selector that
/// differs is `false`.
pub fn verify_merkle_multiproof_with_selectors_40(
    leaves: &[Node40],
    proof: &[Node40],
    indices: &[u64],
    root: &Node40,
    selectors: &[SelectorClaim40],
) -> Result<bool, Merkle40Error> {
    let mut i = 0;
    while i < selectors.len() {
        claim_word(&selectors[i])?;
        gindex_depth_40(selectors[i].index)?;
        i += 1;
    }
    let (keys, nodes) = multiproof_nodes(leaves, proof, indices)?;
    let mut i = 0;
    while i < selectors.len() {
        if find(&keys, selectors[i].index).is_none() {
            return Err(Merkle40Error::IncompleteProof);
        }
        i += 1;
    }
    match find(&keys, 1) {
        Some(position) => {
            if nodes[position] != *root {
                return Ok(false);
            }
        }
        None => return Err(Merkle40Error::IncompleteProof),
    }
    let mut i = 0;
    while i < selectors.len() {
        let word = claim_word(&selectors[i])?;
        match find(&keys, selectors[i].index) {
            Some(position) => {
                if nodes[position] != word {
                    return Ok(false);
                }
            }
            None => return Err(Merkle40Error::IncompleteProof),
        }
        i += 1;
    }
    Ok(true)
}

/// The root of the node at `index` in the tree of height `height` over `chunks`, padded with zero
/// chunks. `index` is at most `height` deep.
fn node_root(chunks: &[Node40], height: usize, index: u64) -> Result<Node40, Merkle40Error> {
    let depth = gindex_depth_40(index)?;
    let below = height - depth;
    // The node covers the leaves `start..start + 2^below`; `start < 2^height <= 2^64`.
    let position = (index - (1u64 << depth)) as u128;
    let start = position << below;
    if start >= chunks.len() as u128 {
        return Ok(ZERO_HASHES_40[below]);
    }
    let start = start as usize;
    let span = 1u128 << below;
    let end = if (start as u128) + span < chunks.len() as u128 {
        start + span as usize
    } else {
        chunks.len()
    };
    let mut buf = try_vec_with_capacity(end - start)?;
    let mut i = start;
    while i < end {
        buf.push(chunks[i]);
        i += 1;
    }
    let root = real_root(&mut buf, 0);
    Ok(virtual_root(root, end - start, below))
}

/// The height of the tree of `chunks` with `limit` leaves, and a check that `index` is in it.
///
/// The height is at most [`MAX_DEPTH_40`] (64); an index is at most 63 deep, so in a tree of
/// height 64 every node but the leaves can be named.
fn tree_height(
    chunks: &[Node40],
    limit: Option<usize>,
    index: u64,
) -> Result<usize, Merkle40Error> {
    let height = ceil_log2_40(capacity(chunks.len(), limit)?);
    if height > MAX_DEPTH_40 || gindex_depth_40(index)? > height {
        return Err(Merkle40Error::InvalidGeneralizedIndex);
    }
    Ok(height)
}

/// The branch of the node at `index` in the tree of [`super::merkleize_40`] of `chunks` and
/// `limit`: the siblings on its path to the root, from the bottom.
///
/// `index` may be any node of the tree down to depth 63: in a tree of height 64, whose leaves
/// a `u64` cannot name, [`Merkle40Error::InvalidGeneralizedIndex`] is only for a node below it.
pub fn compute_merkle_proof_40(
    chunks: &[Node40],
    limit: Option<usize>,
    index: u64,
) -> Result<Vec<Node40>, Merkle40Error> {
    let height = tree_height(chunks, limit, index)?;
    let branch = get_branch_indices(index)?;
    let mut out = try_vec_with_capacity(branch.len())?;
    let mut i = 0;
    while i < branch.len() {
        out.push(node_root(chunks, height, branch[i])?);
        i += 1;
    }
    Ok(out)
}

/// The helper nodes of a multiproof of `indices` in the tree of [`super::merkleize_40`] of
/// `chunks` and `limit`, in the order of [`get_helper_indices`]. The indices are nodes of the
/// tree, as for [`compute_merkle_proof_40`].
pub fn compute_merkle_multiproof_40(
    chunks: &[Node40],
    limit: Option<usize>,
    indices: &[u64],
) -> Result<Vec<Node40>, Merkle40Error> {
    check_indices(indices)?;
    let mut height = 0;
    let mut i = 0;
    while i < indices.len() {
        height = tree_height(chunks, limit, indices[i])?;
        i += 1;
    }
    let helpers = get_helper_indices(indices)?;
    let mut out = try_vec_with_capacity(helpers.len())?;
    let mut i = 0;
    while i < helpers.len() {
        out.push(node_root(chunks, height, helpers[i])?);
        i += 1;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::{merkleize_40, ZERO_NODE_40};
    use super::*;
    use crate::test_nodes::random_nodes;
    use alloc::vec;

    fn claim(index: u64, selector: u8, allow_zero: bool) -> SelectorClaim40 {
        SelectorClaim40 {
            index,
            selector,
            allow_zero,
        }
    }

    #[test]
    fn every_node_of_small_trees_round_trips() {
        let all = random_nodes(40, 7);
        for len in 0..=all.len() {
            for limit in [None, Some(len), Some(2 * len + 1), Some(64)] {
                let chunks = &all[..len];
                let root = merkleize_40(chunks, limit).unwrap();
                let height = ceil_log2_40(capacity(len, limit).unwrap());
                for index in 1..(1u64 << (height + 1)) {
                    let proof = compute_merkle_proof_40(chunks, limit, index).unwrap();
                    let leaf = node_root(chunks, height, index).unwrap();
                    assert_eq!(
                        verify_merkle_proof_40(&leaf, &proof, index, &root),
                        Ok(true)
                    );
                    let mut bad = leaf;
                    bad[0] ^= 1;
                    assert_eq!(
                        verify_merkle_proof_40(&bad, &proof, index, &root),
                        Ok(false)
                    );
                }
                assert_eq!(
                    compute_merkle_proof_40(chunks, limit, 1u64 << (height + 1)),
                    Err(Merkle40Error::InvalidGeneralizedIndex)
                );
            }
        }
    }

    #[test]
    fn root_index_has_an_empty_branch() {
        let root = [5u8; 40];
        assert_eq!(calculate_merkle_root_40(&root, &[], 1), Ok(root));
        assert_eq!(
            calculate_merkle_root_40(&root, &[ZERO_NODE_40], 1),
            Err(Merkle40Error::ProofLengthMismatch)
        );
        assert_eq!(
            calculate_merkle_root_40(&root, &[], 0),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        assert_eq!(calculate_multi_merkle_root_40(&[root], &[], &[1]), Ok(root));
        assert_eq!(
            calculate_multi_merkle_root_40(&[root], &[ZERO_NODE_40], &[1]),
            Err(Merkle40Error::ProofLengthMismatch)
        );
    }

    #[test]
    fn multiproofs_round_trip_and_reject_tampering() {
        let chunks = random_nodes(13, 9);
        let root = merkleize_40(&chunks, Some(16)).unwrap();
        for indices in [
            vec![16u64, 31],
            vec![17, 18, 29],
            vec![2, 6],
            vec![4, 10, 23],
            vec![3],
        ] {
            let proof = compute_merkle_multiproof_40(&chunks, Some(16), &indices).unwrap();
            let leaves: Vec<Node40> = indices
                .iter()
                .map(|&i| node_root(&chunks, 4, i).unwrap())
                .collect();
            assert_eq!(
                verify_merkle_multiproof_40(&leaves, &proof, &indices, &root),
                Ok(true)
            );
            let mut bad = leaves.clone();
            bad[0][3] ^= 0x10;
            assert_eq!(
                verify_merkle_multiproof_40(&bad, &proof, &indices, &root),
                Ok(false)
            );
            if !proof.is_empty() {
                let mut bad = proof.clone();
                bad[0][0] ^= 1;
                assert_eq!(
                    verify_merkle_multiproof_40(&leaves, &bad, &indices, &root),
                    Ok(false)
                );
                assert_eq!(
                    verify_merkle_multiproof_40(&leaves, &proof[1..], &indices, &root),
                    Err(Merkle40Error::ProofLengthMismatch)
                );
            }
            let mut bad_root = root;
            bad_root[39] ^= 1;
            assert_eq!(
                verify_merkle_multiproof_40(&leaves, &proof, &indices, &bad_root),
                Ok(false)
            );
        }
        let leaf = chunks[0];
        assert_eq!(
            calculate_multi_merkle_root_40(&[leaf, leaf], &[], &[16, 16]),
            Err(Merkle40Error::DuplicateIndex)
        );
        assert_eq!(
            calculate_multi_merkle_root_40(&[leaf, leaf], &[], &[8, 16]),
            Err(Merkle40Error::RelatedIndices)
        );
        assert_eq!(
            calculate_multi_merkle_root_40(&[leaf], &[], &[16, 17]),
            Err(Merkle40Error::LeafCountMismatch)
        );
        assert_eq!(
            calculate_multi_merkle_root_40(&[], &[], &[]),
            Err(Merkle40Error::EmptyIndices)
        );
    }

    #[test]
    fn trees_of_the_widest_limit_prove_every_named_node() {
        // A limit of `usize::MAX` chunks is a tree of height `usize::BITS`: 64 on 64-bit
        // targets, one more level than a `u64` index reaches. Its root and every node down to
        // depth 63 still have proofs.
        let chunks = random_nodes(3, 11);
        let limit = Some(usize::MAX);
        let height = usize::BITS as usize;
        let root = merkleize_40(&chunks, limit).unwrap();
        let mut indices = vec![1u64, 2, 3, 4, 7];
        if height == 64 {
            indices.extend([1u64 << 62, 1u64 << 63, (1u64 << 63) + 1, u64::MAX]);
        }
        for &index in &indices {
            let proof = compute_merkle_proof_40(&chunks, limit, index).unwrap();
            assert_eq!(proof.len(), gindex_depth_40(index).unwrap());
            let leaf = node_root(&chunks, height, index).unwrap();
            assert_eq!(
                verify_merkle_proof_40(&leaf, &proof, index, &root),
                Ok(true)
            );
        }
        let deep = if height == 64 {
            vec![1u64 << 63, (1u64 << 63) + 2, 3]
        } else {
            vec![1u64 << 31, (1u64 << 31) + 2, 3]
        };
        let proof = compute_merkle_multiproof_40(&chunks, limit, &deep).unwrap();
        let leaves: Vec<Node40> = deep
            .iter()
            .map(|&i| node_root(&chunks, height, i).unwrap())
            .collect();
        assert_eq!(
            verify_merkle_multiproof_40(&leaves, &proof, &deep, &root),
            Ok(true)
        );
        // A tree of 2^63 leaves is covered down to its leaves, and no further.
        if height == 64 {
            let limit = Some(1usize << 63);
            let root = merkleize_40(&chunks, limit).unwrap();
            let leaf = 1u64 << 63;
            let proof = compute_merkle_proof_40(&chunks, limit, leaf + 1).unwrap();
            assert_eq!(
                verify_merkle_proof_40(&chunks[1], &proof, leaf + 1, &root),
                Ok(true)
            );
        }
        let shallow = Some(4);
        assert_eq!(
            compute_merkle_proof_40(&chunks, shallow, 8),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        assert_eq!(
            compute_merkle_multiproof_40(&chunks, shallow, &[5, 8]),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
    }

    #[test]
    fn selector_claims_are_checked_against_the_branch() {
        // A union at the root: the option's root at 2, its selector word at 3.
        let option = [7u8; 40];
        let word = union_selector_word_40(1).unwrap();
        let root = hash_pair(&option, &word);
        let verify = |claims: &[SelectorClaim40]| {
            verify_merkle_proof_with_selectors_40(&option, &[word], 2, &root, claims)
        };
        assert_eq!(verify(&[]), Ok(true));
        assert_eq!(verify(&[claim(3, 1, true)]), Ok(true));
        // The same word as a compatible union selector.
        assert_eq!(verify(&[claim(3, 1, false)]), Ok(true));
        // The branch and the root are valid, the selector is not the claimed one.
        assert_eq!(verify(&[claim(3, 0, true)]), Ok(false));
        assert_eq!(verify(&[claim(3, 2, false)]), Ok(false));
        // A claim on the path is checked against the node rebuilt there.
        assert_eq!(verify(&[claim(1, 1, true)]), Ok(false));
        // Claims outside their range, or at a node the branch does not authenticate.
        assert_eq!(
            verify(&[claim(3, 0, false)]),
            Err(Merkle40Error::InvalidSelector)
        );
        assert_eq!(
            verify(&[claim(3, 128, true)]),
            Err(Merkle40Error::InvalidUnionSelector)
        );
        assert_eq!(
            verify(&[claim(0, 1, true)]),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        assert_eq!(
            verify(&[claim(5, 1, true)]),
            Err(Merkle40Error::IncompleteProof)
        );
        // A wrong root is `false` even with a valid claim.
        let mut bad_root = root;
        bad_root[0] ^= 1;
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&option, &[word], 2, &bad_root, &[]),
            Ok(false)
        );
        // The whole 40-byte word is compared: the right first byte with a non-zero tail fails.
        let mut forged = word;
        forged[39] = 1;
        let forged_root = hash_pair(&option, &forged);
        assert_eq!(
            verify_merkle_proof_with_selectors_40(
                &option,
                &[forged],
                2,
                &forged_root,
                &[claim(3, 1, true)]
            ),
            Ok(false)
        );
        // A leaf inside the option: the selector word is the sibling one level up.
        let (a, b) = ([1u8; 40], [2u8; 40]);
        let word = selector_word_40(9).unwrap();
        let root = hash_pair(&hash_pair(&a, &b), &word);
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&a, &[b, word], 4, &root, &[claim(3, 9, false)]),
            Ok(true)
        );
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&a, &[b, word], 4, &root, &[claim(3, 8, false)]),
            Ok(false)
        );
        // `b`, the sibling of the leaf, is authenticated too.
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&a, &[b, word], 4, &root, &[claim(5, 2, true)]),
            Ok(false)
        );
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&a, &[b, word], 4, &root, &[claim(6, 9, false)]),
            Err(Merkle40Error::IncompleteProof)
        );
    }

    #[test]
    fn multiproof_selector_claims_are_checked_against_the_tree() {
        let (a, b) = ([1u8; 40], [2u8; 40]);
        let word = selector_word_40(5).unwrap();
        let root = hash_pair(&hash_pair(&a, &b), &word);
        assert_eq!(get_helper_indices(&[4, 5]), Ok(vec![3]));
        let verify = |root: &Node40, proof: &[Node40], claims: &[SelectorClaim40]| {
            verify_merkle_multiproof_with_selectors_40(&[a, b], proof, &[4, 5], root, claims)
        };
        assert_eq!(verify(&root, &[word], &[claim(3, 5, false)]), Ok(true));
        assert_eq!(verify(&root, &[word], &[claim(3, 6, false)]), Ok(false));
        assert_eq!(verify(&root, &[word], &[claim(2, 5, false)]), Ok(false));
        assert_eq!(
            verify(&root, &[word], &[claim(6, 5, false)]),
            Err(Merkle40Error::IncompleteProof)
        );
        assert_eq!(
            verify(&root, &[word], &[claim(3, 0, false)]),
            Err(Merkle40Error::InvalidSelector)
        );
        assert_eq!(
            verify(&root, &[], &[claim(3, 5, false)]),
            Err(Merkle40Error::ProofLengthMismatch)
        );
        let mut forged = word;
        forged[20] = 1;
        let forged_root = hash_pair(&hash_pair(&a, &b), &forged);
        assert_eq!(
            verify(&forged_root, &[forged], &[claim(3, 5, false)]),
            Ok(false)
        );
        assert_eq!(verify(&forged_root, &[forged], &[]), Ok(true));
    }
}
