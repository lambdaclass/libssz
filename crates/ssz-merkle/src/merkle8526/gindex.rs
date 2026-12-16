//! Generalized indices: the node `1` is the root, and the children of `i` are `2i` and `2i + 1`.
//!
//! A tree of 40-byte nodes uses the same indices as a SHA-256 one; only the depth of a value in
//! it can differ, since a chunk holds more basic values (EIP-8526).
//!
//! An index is a `u64`, so it names the nodes at depths 0 to 63: every node of a tree of up to
//! `2^63` leaves. A taller tree (height 64, which only a limit above `2^63` chunks asks for)
//! keeps every node down to depth 63 addressable, its root `1` included, but its leaves at depth
//! 64 have no `u64` index.
//!
//! The sets of indices that a multiproof needs are sorted vectors, reserved before they are
//! filled: a size that overflows or an allocation that fails is
//! [`Merkle40Error::AllocationFailed`], never a panic or an abort.

use alloc::vec::Vec;

use super::{try_vec_with_capacity, Merkle40Error};

/// The deepest node a `u64` generalized index names.
pub(crate) const MAX_GINDEX_DEPTH_40: usize = 63;

/// The depth of a generalized index: 0 for the root `1`, `floor(log2(index))` below it, at most
/// 63. [`Merkle40Error::InvalidGeneralizedIndex`] for 0, which names no node.
#[inline]
pub fn gindex_depth_40(index: u64) -> Result<usize, Merkle40Error> {
    if index == 0 {
        return Err(Merkle40Error::InvalidGeneralizedIndex);
    }
    Ok(63 - index.leading_zeros() as usize)
}

/// The index of the node at `inner` in the subtree rooted at `outer`: `inner`'s path appended
/// to `outer`'s. [`Merkle40Error::InvalidGeneralizedIndex`] for 0, or for a node deeper than 63.
pub(crate) fn concat_gindices_40(outer: u64, inner: u64) -> Result<u64, Merkle40Error> {
    let outer_depth = gindex_depth_40(outer)?;
    let inner_depth = gindex_depth_40(inner)?;
    if outer_depth + inner_depth > MAX_GINDEX_DEPTH_40 {
        return Err(Merkle40Error::InvalidGeneralizedIndex);
    }
    Ok((outer << inner_depth) | (inner ^ (1u64 << inner_depth)))
}

/// The siblings of the nodes on the path from `index` up to the root, from the bottom: the
/// indices of a Merkle branch. Empty for the root.
pub fn get_branch_indices(index: u64) -> Result<Vec<u64>, Merkle40Error> {
    let depth = gindex_depth_40(index)?;
    let mut out = try_vec_with_capacity(depth)?;
    let mut i = index;
    while i > 1 {
        out.push(i ^ 1);
        i >>= 1;
    }
    Ok(out)
}

/// `indices`, sorted, in a vector reserved for them.
fn sorted_copy(indices: &[u64]) -> Result<Vec<u64>, Merkle40Error> {
    let mut sorted = try_vec_with_capacity(indices.len())?;
    sorted.extend_from_slice(indices);
    sorted.sort_unstable();
    Ok(sorted)
}

/// Checks the indices of a multiproof: at least one, none 0, none repeated, and none an
/// ancestor of another (its node would be computed from the other, and could disagree with it).
pub(crate) fn check_indices(indices: &[u64]) -> Result<(), Merkle40Error> {
    if indices.is_empty() {
        return Err(Merkle40Error::EmptyIndices);
    }
    let mut i = 0;
    while i < indices.len() {
        if indices[i] == 0 {
            return Err(Merkle40Error::InvalidGeneralizedIndex);
        }
        i += 1;
    }
    let sorted = sorted_copy(indices)?;
    let mut i = 1;
    while i < sorted.len() {
        if sorted[i] == sorted[i - 1] {
            return Err(Merkle40Error::DuplicateIndex);
        }
        i += 1;
    }
    // At most 63 ancestors per index.
    let mut i = 0;
    while i < sorted.len() {
        let mut up = sorted[i] >> 1;
        while up >= 1 {
            if sorted.binary_search(&up).is_ok() {
                return Err(Merkle40Error::RelatedIndices);
            }
            up >>= 1;
        }
        i += 1;
    }
    Ok(())
}

/// The number of nodes on the paths of `indices` below the root: the sum of their depths.
pub(crate) fn path_node_count(indices: &[u64]) -> Result<usize, Merkle40Error> {
    let mut count: usize = 0;
    let mut i = 0;
    while i < indices.len() {
        count = match count.checked_add(gindex_depth_40(indices[i])?) {
            Some(total) => total,
            None => return Err(Merkle40Error::AllocationFailed),
        };
        i += 1;
    }
    Ok(count)
}

/// The nodes a multiproof of `indices` carries: the siblings on the paths of the indices that are
/// not themselves on one of the paths, sorted from the highest index down. The indices are
/// checked as for [`super::calculate_multi_merkle_root_40`].
pub fn get_helper_indices(indices: &[u64]) -> Result<Vec<u64>, Merkle40Error> {
    check_indices(indices)?;
    let count = path_node_count(indices)?;
    let mut path = try_vec_with_capacity(count)?;
    let mut branch = try_vec_with_capacity(count)?;
    let mut i = 0;
    while i < indices.len() {
        let mut node = indices[i];
        while node > 1 {
            path.push(node);
            branch.push(node ^ 1);
            node >>= 1;
        }
        i += 1;
    }
    path.sort_unstable();
    path.dedup();
    branch.sort_unstable();
    branch.dedup();
    let mut out = try_vec_with_capacity(branch.len())?;
    let mut i = branch.len();
    while i > 0 {
        i -= 1;
        if path.binary_search(&branch[i]).is_err() {
            out.push(branch[i]);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn depths() {
        assert_eq!(
            gindex_depth_40(0),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        assert_eq!(gindex_depth_40(1), Ok(0));
        assert_eq!(gindex_depth_40(2), Ok(1));
        assert_eq!(gindex_depth_40(7), Ok(2));
        assert_eq!(gindex_depth_40(u64::MAX), Ok(63));
    }

    #[test]
    fn concatenation() {
        assert_eq!(concat_gindices_40(1, 5), Ok(5));
        assert_eq!(concat_gindices_40(5, 1), Ok(5));
        assert_eq!(concat_gindices_40(2, 3), Ok(5));
        assert_eq!(concat_gindices_40(6, 13), Ok(53));
        assert_eq!(concat_gindices_40(1u64 << 62, 3), Ok((1u64 << 63) | 1));
        assert_eq!(
            concat_gindices_40(1u64 << 63, 2),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        assert_eq!(
            concat_gindices_40(0, 2),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
    }

    #[test]
    fn branches_and_helpers() {
        assert_eq!(get_branch_indices(1), Ok(vec![]));
        assert_eq!(get_branch_indices(4), Ok(vec![5, 3]));
        assert_eq!(get_branch_indices(8), Ok(vec![9, 5, 3]));
        assert_eq!(get_helper_indices(&[4, 6]), Ok(vec![7, 5]));
        assert_eq!(get_helper_indices(&[1]), Ok(vec![]));
        assert_eq!(get_helper_indices(&[]), Err(Merkle40Error::EmptyIndices));
        assert_eq!(
            get_helper_indices(&[4, 4]),
            Err(Merkle40Error::DuplicateIndex)
        );
        assert_eq!(
            get_helper_indices(&[2, 4]),
            Err(Merkle40Error::RelatedIndices)
        );
        assert_eq!(
            get_helper_indices(&[9, 1]),
            Err(Merkle40Error::RelatedIndices)
        );
        assert_eq!(
            get_helper_indices(&[0]),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        // Deep and shallow indices together, in any order.
        assert_eq!(get_helper_indices(&[3, 8]), Ok(vec![9, 5]));
        assert_eq!(get_helper_indices(&[8, 3]), Ok(vec![9, 5]));
        assert_eq!(get_helper_indices(&[16, 17, 5]), Ok(vec![9, 3]));
        assert_eq!(
            get_helper_indices(&[u64::MAX, u64::MAX - 1]).map(|h| h.len()),
            Ok(62)
        );
    }

    #[test]
    fn path_node_counts_are_checked() {
        assert_eq!(path_node_count(&[1, 2, 8, u64::MAX]), Ok(67));
        assert_eq!(
            path_node_count(&[0]),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
    }
}
