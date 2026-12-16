//! Typed proof paths: from a [`Schema40`] and a path of field names and indices to the
//! generalized index of a node, with the selector of every union on the way.
//!
//! The options of a union share their generalized indices (EIP-8016), so the index of a field
//! inside an option does not say which option holds it. [`resolve_path_40`] records a
//! [`SelectorClaim40`] for each union the path enters, and [`verify_path_40`] checks them against
//! the proof, together with the leaf and the root.
//!
//! The trees are those of EIP-8526: 40-byte chunks, `40 / size_of(T)` basic values per chunk,
//! 320 bits per bitfield chunk, the length of a list mixed in on the right (index 3), the
//! progressive trees of EIP-7916 (each window subtree the left child of the node whose right
//! child holds the rest), the `active_fields` of EIP-7495 mixed in on the right, and the selector
//! of a union mixed in on the right.

use alloc::vec::Vec;

use super::gindex::{concat_gindices_40, MAX_GINDEX_DEPTH_40};
use super::schema::{as_sequence, progressive_layout_ok};
use super::{
    ceil_div, ceil_log2_40, try_vec_with_capacity, verify_merkle_proof_with_selectors_40, window,
    Merkle40Error, Node40, Schema40, BITS_PER_CHUNK_40,
};

/// One step of a path into a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathStep40 {
    /// The field of this name of a `Container` or a `ProgressiveContainer`.
    Field(&'static str),
    /// The element at this index of a vector, list, bitfield or byte sequence (the chunk that
    /// holds it, for packed values and bits); or the option of this selector of a `Union` or a
    /// `CompatibleUnion`, which the path enters.
    Index(usize),
    /// The length mixed into a list, a bitlist or a byte list, progressive or not.
    Length,
    /// The `active_fields` word mixed into a `ProgressiveContainer`.
    ActiveFields,
    /// The selector word mixed into a `Union` or a `CompatibleUnion`.
    Selector,
}

/// A claim that the node at `index` is the selector word of `selector`: a `Union` selector
/// (`0..=127`) when `allow_zero`, a `CompatibleUnion` one (`1..=127`) otherwise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelectorClaim40 {
    /// The generalized index of the selector word.
    pub index: u64,
    /// The selector the union must hold.
    pub selector: u8,
    /// Whether 0 is a legal selector: `true` for a `Union`, `false` for a `CompatibleUnion`.
    pub allow_zero: bool,
}

/// The generalized index a path leads to, and the selector of each union it enters, from the
/// outermost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedPath40 {
    /// The generalized index of the node at the end of the path.
    pub index: u64,
    /// The selector claims of the unions the path enters.
    pub selectors: Vec<SelectorClaim40>,
}

/// `boolean`, the element of a bitfield.
static BOOL: Schema40 = Schema40::Bool;

/// One step resolved: the index of the node in the tree of the type before the step, the type of
/// the node (none past a basic value, a length, a word, or a `None` option), and the selector
/// the step requires, for an entered union.
struct Step<'a> {
    index: u64,
    next: Option<&'a Schema40>,
    claim: Option<(u8, bool)>,
}

/// The index of leaf `position` of a subtree of `chunks` leaves, under the node `base` (1 for the
/// type's root, 2 for the left child of a list's length mix-in).
fn leaf_index(base: u64, chunks: usize, position: usize) -> Result<u64, Merkle40Error> {
    let depth = ceil_log2_40(chunks);
    if depth > MAX_GINDEX_DEPTH_40 {
        return Err(Merkle40Error::InvalidGeneralizedIndex);
    }
    let leaf = (1u64 << depth) | position as u64;
    concat_gindices_40(base, leaf)
}

/// The index of chunk `position` of an EIP-7916 progressive tree under the node `base`: window
/// `k` holds `4^k` chunks, and is the left child of the node whose right child holds the next
/// windows.
fn progressive_index(base: u64, position: usize) -> Result<u64, Merkle40Error> {
    let mut node: u64 = 1;
    let mut start: usize = 0;
    let mut k = 0;
    loop {
        let (size, depth) = window(k);
        let end = start.saturating_add(size);
        if position < end {
            let subtree = concat_gindices_40(node, 2)?;
            if depth > MAX_GINDEX_DEPTH_40 {
                return Err(Merkle40Error::InvalidGeneralizedIndex);
            }
            let leaf = (1u64 << depth) | (position - start) as u64;
            let within = concat_gindices_40(subtree, leaf)?;
            return concat_gindices_40(base, within);
        }
        node = concat_gindices_40(node, 3)?;
        start = end;
        k += 1;
    }
}

/// The chunk of element `i` of a sequence of `element`, and the chunks of `count` elements:
/// `40 / size` values to a chunk for a basic type, one chunk each otherwise.
fn element_chunk(element: &Schema40, i: usize, count: usize) -> (usize, usize) {
    let per_chunk = match element {
        Schema40::Bool => 40,
        Schema40::Uint(size) if *size > 0 && *size <= 40 => 40 / *size,
        _ => 1,
    };
    (i / per_chunk, ceil_div(count, per_chunk))
}

/// Whether the `Union` options are legal: 1 to 128 of them, `None` only first, and not alone.
fn union_ok(options: &[Option<&Schema40>]) -> bool {
    if options.is_empty() || options.len() > 128 {
        return false;
    }
    let mut i = 1;
    while i < options.len() {
        if options[i].is_none() {
            return false;
        }
        i += 1;
    }
    !(options.len() == 1 && options[0].is_none())
}

/// Resolves `step` in `schema`.
fn resolve_step<'a>(schema: &'a Schema40, step: &PathStep40) -> Result<Step<'a>, Merkle40Error> {
    let leaf = |index: u64, next: Option<&'a Schema40>| Step {
        index,
        next,
        claim: None,
    };
    if let Some((element, n, is_list)) = as_sequence(schema) {
        if !is_list && n == 0 {
            return Err(Merkle40Error::InvalidDeclaration);
        }
        let base = if is_list { 2 } else { 1 };
        return match step {
            PathStep40::Index(i) if *i < n => {
                let (position, chunks) = element_chunk(element, *i, n);
                Ok(leaf(leaf_index(base, chunks, position)?, Some(element)))
            }
            PathStep40::Length if is_list => Ok(leaf(3, None)),
            _ => Err(Merkle40Error::InvalidPath),
        };
    }
    match schema {
        Schema40::Bitvector(n) | Schema40::Bitlist(n) => {
            let is_list = matches!(schema, Schema40::Bitlist(_));
            if !is_list && *n == 0 {
                return Err(Merkle40Error::InvalidDeclaration);
            }
            let base = if is_list { 2 } else { 1 };
            match step {
                PathStep40::Index(i) if *i < *n => {
                    let chunks = ceil_div(*n, BITS_PER_CHUNK_40);
                    let index = leaf_index(base, chunks, *i / BITS_PER_CHUNK_40)?;
                    Ok(leaf(index, Some(&BOOL)))
                }
                PathStep40::Length if is_list => Ok(leaf(3, None)),
                _ => Err(Merkle40Error::InvalidPath),
            }
        }
        Schema40::ProgressiveBitlist => match step {
            PathStep40::Index(i) => {
                let index = progressive_index(2, *i / BITS_PER_CHUNK_40)?;
                Ok(leaf(index, Some(&BOOL)))
            }
            PathStep40::Length => Ok(leaf(3, None)),
            _ => Err(Merkle40Error::InvalidPath),
        },
        Schema40::ProgressiveList(element) => match step {
            PathStep40::Index(i) => {
                let (position, _) = element_chunk(element, *i, 0);
                Ok(leaf(progressive_index(2, position)?, Some(*element)))
            }
            PathStep40::Length => Ok(leaf(3, None)),
            _ => Err(Merkle40Error::InvalidPath),
        },
        Schema40::Container(fields) => {
            if fields.is_empty() {
                return Err(Merkle40Error::InvalidDeclaration);
            }
            let name = match step {
                PathStep40::Field(name) => *name,
                _ => return Err(Merkle40Error::InvalidPath),
            };
            let mut found: Option<usize> = None;
            let mut k = 0;
            while k < fields.len() {
                if fields[k].0 == name {
                    if found.is_some() {
                        return Err(Merkle40Error::InvalidDeclaration);
                    }
                    found = Some(k);
                }
                k += 1;
            }
            match found {
                Some(k) => Ok(leaf(leaf_index(1, fields.len(), k)?, Some(fields[k].1))),
                None => Err(Merkle40Error::InvalidPath),
            }
        }
        Schema40::ProgressiveContainer {
            active_fields,
            fields,
        } => {
            if !progressive_layout_ok(active_fields, fields.len()) {
                return Err(Merkle40Error::InvalidDeclaration);
            }
            let name = match step {
                PathStep40::Field(name) => *name,
                PathStep40::ActiveFields => return Ok(leaf(3, None)),
                _ => return Err(Merkle40Error::InvalidPath),
            };
            // The field `k` is at the position of the `k`-th active entry.
            let mut found: Option<(usize, usize)> = None;
            let mut position = 0;
            let mut k = 0;
            while position < active_fields.len() {
                if active_fields[position] {
                    if fields[k].0 == name {
                        if found.is_some() {
                            return Err(Merkle40Error::InvalidDeclaration);
                        }
                        found = Some((position, k));
                    }
                    k += 1;
                }
                position += 1;
            }
            match found {
                Some((position, k)) => Ok(leaf(progressive_index(2, position)?, Some(fields[k].1))),
                None => Err(Merkle40Error::InvalidPath),
            }
        }
        Schema40::Union(options) => {
            if !union_ok(options) {
                return Err(Merkle40Error::InvalidDeclaration);
            }
            match step {
                PathStep40::Index(i) if *i < options.len() => Ok(Step {
                    index: 2,
                    next: options[*i],
                    claim: Some((*i as u8, true)),
                }),
                PathStep40::Selector => Ok(leaf(3, None)),
                _ => Err(Merkle40Error::InvalidPath),
            }
        }
        Schema40::CompatibleUnion(options) => {
            // `resolve_path_40` has validated the options, compatibility included.
            match step {
                PathStep40::Index(i) => {
                    let mut j = 0;
                    while j < options.len() {
                        if options[j].0 as usize == *i {
                            return Ok(Step {
                                index: 2,
                                next: Some(options[j].1),
                                claim: Some((options[j].0, false)),
                            });
                        }
                        j += 1;
                    }
                    Err(Merkle40Error::InvalidPath)
                }
                PathStep40::Selector => Ok(leaf(3, None)),
                _ => Err(Merkle40Error::InvalidPath),
            }
        }
        // Basic values have no inner node; the sequences were resolved above.
        _ => Err(Merkle40Error::InvalidPath),
    }
}

/// The generalized index of the node that `path` leads to in a value of type `schema`, and a
/// [`SelectorClaim40`] for each `Union` (`allow_zero`) and `CompatibleUnion` the path enters, at
/// the index of the union's selector word.
///
/// [`PathStep40::Index`] enters the option of that selector. An index into a packed basic
/// sequence or a bitfield leads to the chunk that holds the value.
///
/// The whole of `schema` must be a legal type, not only the types on the path: anything else is
/// the error of [`Schema40::validate`]. A step that the type does not have is
/// [`Merkle40Error::InvalidPath`]; a node deeper than 63 levels is
/// [`Merkle40Error::InvalidGeneralizedIndex`].
///
/// # Lists: a chunk, not a member
///
/// On a `List`, a `ByteList`, a `Bitlist`, a `ProgressiveList` or a `ProgressiveBitlist`,
/// [`PathStep40::Index`]`(i)` resolves from the type alone, whatever the length of the value: any
/// `i` below the limit of a bounded list, and any `i` of a progressive one. A proof at that index
/// authenticates the 40-byte chunk at that slot of the tree, and nothing else. Past the length
/// the slot holds zero padding, which verifies like any chunk (in a progressive list, a slot past
/// the last window the value has is in no tree, and no proof reaches it). A chunk of packed values
/// or of bits also covers indices past the length, as zeros. So a verified chunk does not prove
/// that element `i` exists: an application that proves membership must also authenticate the
/// length, at [`PathStep40::Length`] against the same root, and check `i` against it.
pub fn resolve_path_40(
    schema: &Schema40,
    path: &[PathStep40],
) -> Result<ResolvedPath40, Merkle40Error> {
    schema.validate()?;
    let mut selectors = try_vec_with_capacity(path.len())?;
    let mut current: Option<&Schema40> = Some(schema);
    let mut index: u64 = 1;
    let mut i = 0;
    while i < path.len() {
        let schema = match current {
            Some(schema) => schema,
            None => return Err(Merkle40Error::InvalidPath),
        };
        let step = resolve_step(schema, &path[i])?;
        if let Some((selector, allow_zero)) = step.claim {
            selectors.push(SelectorClaim40 {
                index: concat_gindices_40(index, 3)?,
                selector,
                allow_zero,
            });
        }
        index = concat_gindices_40(index, step.index)?;
        current = step.next;
        i += 1;
    }
    Ok(ResolvedPath40 { index, selectors })
}

/// Whether `leaf` and its branch `proof` rebuild `root` at the node that `path` leads to in a
/// value of type `schema`, holding the option of every union on the way.
///
/// On a `List`, a `ByteList`, a `Bitlist`, a `ProgressiveList` or a `ProgressiveBitlist`, a
/// `true` for a [`PathStep40::Index`]`(i)` step authenticates the 40-byte chunk at that slot of
/// the tree, zero padding included, not the membership of element `i`: to prove that it exists,
/// also verify the length at [`PathStep40::Length`] against the same root and check `i` against
/// it (see [`resolve_path_40`]).
///
/// The errors are those of [`resolve_path_40`], [`Schema40::validate`]'s included, and of
/// [`super::verify_merkle_proof_with_selectors_40`]; a root or a selector that differs is
/// `false`.
pub fn verify_path_40(
    schema: &Schema40,
    path: &[PathStep40],
    leaf: &Node40,
    proof: &[Node40],
    root: &Node40,
) -> Result<bool, Merkle40Error> {
    let resolved = resolve_path_40(schema, path)?;
    verify_merkle_proof_with_selectors_40(leaf, proof, resolved.index, root, &resolved.selectors)
}

#[cfg(test)]
mod tests {
    use super::super::{
        compute_merkle_proof_40, list_root_40, merkleize_progressive_40, mix_in_length_40,
        mix_in_union_selector_40, pack_basic_40, progressive_list_root_40, ZERO_NODE_40,
    };
    use super::*;
    use alloc::vec;

    fn resolve(schema: &Schema40, path: &[PathStep40]) -> Result<u64, Merkle40Error> {
        resolve_path_40(schema, path).map(|r| r.index)
    }

    const U64: Schema40 = Schema40::Uint(8);
    /// `Container { a: uint64, b: uint64 }`.
    const AB: Schema40 = Schema40::Container(&[("a", &U64), ("b", &U64)]);

    #[test]
    fn sequences_resolve_to_their_chunks() {
        use PathStep40::*;
        // `List[uint64, 100]`: 5 per chunk, 20 chunks, depth 5 under the length mix-in.
        let list = Schema40::List(&U64, 100);
        assert_eq!(resolve(&list, &[Index(0)]), Ok(64));
        assert_eq!(resolve(&list, &[Index(7)]), Ok(65));
        assert_eq!(resolve(&list, &[Index(99)]), Ok(64 + 19));
        assert_eq!(resolve(&list, &[Length]), Ok(3));
        assert_eq!(
            resolve(&list, &[Index(100)]),
            Err(Merkle40Error::InvalidPath)
        );
        assert_eq!(
            resolve(&list, &[Field("x")]),
            Err(Merkle40Error::InvalidPath)
        );
        assert_eq!(
            resolve(&list, &[Index(0), Index(0)]),
            Err(Merkle40Error::InvalidPath)
        );
        // Vectors have no length; byte vectors are vectors of `uint8`.
        let bytes = Schema40::ByteVector(81);
        assert_eq!(resolve(&bytes, &[Index(80)]), Ok(4 + 2));
        assert_eq!(resolve(&bytes, &[Length]), Err(Merkle40Error::InvalidPath));
        assert_eq!(resolve(&Schema40::ByteList(81), &[Index(80)]), Ok(8 + 2));
        // `uint128` and `uint256` are two and one to a chunk.
        let wide = Schema40::Vector(&Schema40::Uint(16), 5);
        assert_eq!(resolve(&wide, &[Index(4)]), Ok(4 + 2));
        let wide = Schema40::Vector(&Schema40::Uint(32), 3);
        assert_eq!(resolve(&wide, &[Index(2)]), Ok(4 + 2));
        // Bitfields hold 320 bits to a chunk.
        assert_eq!(resolve(&Schema40::Bitvector(641), &[Index(640)]), Ok(4 + 2));
        assert_eq!(resolve(&Schema40::Bitlist(641), &[Index(319)]), Ok(8));
        assert_eq!(resolve(&Schema40::Bitlist(641), &[Length]), Ok(3));
        // Composite elements are one chunk each, and the path goes on inside them.
        let vector = Schema40::Vector(&AB, 3);
        assert_eq!(resolve(&vector, &[Index(2), Field("b")]), Ok(6 * 2 + 1));
        // Zero-length vectors are illegal; empty lists are not.
        assert_eq!(
            resolve(&Schema40::ByteVector(0), &[Index(0)]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            resolve(&Schema40::Bitvector(0), &[Index(0)]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(resolve(&Schema40::ByteList(0), &[Length]), Ok(3));
    }

    #[test]
    fn progressive_trees() {
        use PathStep40::*;
        // Windows of 1, 4, 16 chunks: window `k` is the left child after `k` right steps.
        let list = Schema40::ProgressiveList(&Schema40::Container(&[("a", &U64)]));
        // Under the length mix-in (2): window 0 at 2, window 1 at 6 (leaves 24 to 27), window 2
        // at 14 (leaves 224 to 239); `concat(2, x)` adds `2^depth(x)`.
        assert_eq!(resolve(&list, &[Index(0)]), Ok(4));
        assert_eq!(resolve(&list, &[Index(1)]), Ok(24 + 16));
        assert_eq!(resolve(&list, &[Index(4)]), Ok(27 + 16));
        assert_eq!(resolve(&list, &[Index(5)]), Ok(224 + 128));
        assert_eq!(resolve(&list, &[Length]), Ok(3));
        assert_eq!(
            resolve(&list, &[Index(usize::MAX)]),
            Err(Merkle40Error::InvalidGeneralizedIndex)
        );
        let bits = Schema40::ProgressiveBitlist;
        assert_eq!(resolve(&bits, &[Index(319)]), Ok(4));
        assert_eq!(resolve(&bits, &[Index(320)]), Ok(24 + 16));
        let pc = Schema40::ProgressiveContainer {
            active_fields: &[true, false, true],
            fields: &[("a", &U64), ("c", &U64)],
        };
        assert_eq!(resolve(&pc, &[Field("a")]), Ok(4));
        assert_eq!(resolve(&pc, &[Field("c")]), Ok(25 + 16));
        assert_eq!(resolve(&pc, &[ActiveFields]), Ok(3));
        assert_eq!(resolve(&pc, &[Field("b")]), Err(Merkle40Error::InvalidPath));
        let bad = Schema40::ProgressiveContainer {
            active_fields: &[true, true],
            fields: &[("a", &U64)],
        };
        assert_eq!(
            resolve(&bad, &[Field("a")]),
            Err(Merkle40Error::InvalidDeclaration)
        );
    }

    #[test]
    fn progressive_indices_match_the_roots() {
        // A proof built over the windows of a progressive list of `uint64` reaches its root.
        let values: Vec<u64> = (1..=37).collect();
        let root = progressive_list_root_40(&values).unwrap();
        let chunks = pack_basic_40(&values).unwrap();
        assert_eq!(
            mix_in_length_40(&merkleize_progressive_40(&chunks).unwrap(), 37),
            root
        );
        let schema = Schema40::ProgressiveList(&U64);
        // Element 36 is in chunk 7, the third chunk of window 2 (chunks 5 to 20).
        let resolved = resolve_path_40(&schema, &[PathStep40::Index(36)]).unwrap();
        assert!(resolved.selectors.is_empty());
        let window2 = &chunks[5..];
        let mut proof = compute_merkle_proof_40(window2, Some(16), 16 + 2).unwrap();
        let rest = ZERO_NODE_40;
        let window0 = chunks[0];
        let window1 = super::super::merkleize_40(&chunks[1..5], Some(4)).unwrap();
        proof.extend([rest, window1, window0, super::super::length_word_40(37)]);
        assert_eq!(
            verify_path_40(&schema, &[PathStep40::Index(36)], &chunks[7], &proof, &root),
            Ok(true)
        );
    }

    #[test]
    fn unions_record_their_selectors() {
        use PathStep40::*;
        const UNION: Schema40 = Schema40::Union(&[None, Some(&AB), Some(&U64)]);
        let union = UNION;
        let r = resolve_path_40(&union, &[Index(1), Field("b")]).unwrap();
        assert_eq!(r.index, 5);
        assert_eq!(
            r.selectors,
            vec![SelectorClaim40 {
                index: 3,
                selector: 1,
                allow_zero: true
            }]
        );
        // The `None` option has no inside.
        let r = resolve_path_40(&union, &[Index(0)]).unwrap();
        assert_eq!(r.index, 2);
        assert_eq!(r.selectors[0].selector, 0);
        assert_eq!(
            resolve(&union, &[Index(0), Field("a")]),
            Err(Merkle40Error::InvalidPath)
        );
        assert_eq!(resolve(&union, &[Selector]), Ok(3));
        assert_eq!(
            resolve(&union, &[Index(3)]),
            Err(Merkle40Error::InvalidPath)
        );
        // Nested in a list and in a compatible union: each claim at its absolute index.
        let list = Schema40::List(&Schema40::CompatibleUnion(&[(7, &UNION)]), 4);
        let r = resolve_path_40(&list, &[Index(3), Index(7), Index(1), Field("a")]).unwrap();
        // Element 3 of 4 is node 11 (leaves 8 to 11 under the length mix-in); its option is 22,
        // with the selector at 23; the inner option is 44, with the selector at 45.
        assert_eq!(r.index, 88);
        assert_eq!(
            r.selectors,
            vec![
                SelectorClaim40 {
                    index: 23,
                    selector: 7,
                    allow_zero: false
                },
                SelectorClaim40 {
                    index: 45,
                    selector: 1,
                    allow_zero: true
                },
            ]
        );
        assert_eq!(
            resolve(&list, &[Index(3), Index(8)]),
            Err(Merkle40Error::InvalidPath)
        );
        // Illegal unions.
        assert_eq!(
            resolve(&Schema40::Union(&[None]), &[Selector]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            resolve(&Schema40::Union(&[Some(&U64), None]), &[Selector]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        let bad = Schema40::CompatibleUnion(&[(1, &U64), (2, &Schema40::Bool)]);
        assert_eq!(
            resolve(&bad, &[Index(1)]),
            Err(Merkle40Error::IncompatibleOptions)
        );
    }

    #[test]
    fn union_paths_verify_selectors() {
        use PathStep40::*;
        // `Union[None, List[uint64, 8]]` holding option 1: a proof of the list's length.
        let schema = Schema40::Union(&[None, Some(&Schema40::List(&U64, 8))]);
        let values = [5u64, 6, 7];
        let list = list_root_40(&values, 8).unwrap();
        let root = mix_in_union_selector_40(&list, 1).unwrap();
        let chunks_root = super::super::merkleize_basic_40(&values, Some(2)).unwrap();
        let length = super::super::length_word_40(3);
        let selector = super::super::union_selector_word_40(1).unwrap();
        let proof = [chunks_root, selector];
        assert_eq!(
            verify_path_40(&schema, &[Index(1), Length], &length, &proof, &root),
            Ok(true)
        );
        // The same index under the claim of the `None` option is refused.
        let resolved = resolve_path_40(&schema, &[Index(1), Length]).unwrap();
        assert_eq!(resolved.index, 5);
        let mut claims = resolved.selectors.clone();
        claims[0].selector = 0;
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&length, &proof, resolved.index, &root, &claims),
            Ok(false)
        );
        assert_eq!(
            verify_path_40(&schema, &[Selector], &selector, &[list], &root),
            Ok(true)
        );
    }

    #[test]
    fn the_whole_schema_is_validated() {
        use PathStep40::*;
        // `CompatibleUnion({1: bool, 2: uint64})` is illegal, behind the `None` option of a
        // union that is the only option of a compatible union, or in a field off the path.
        const MIXED: Schema40 = Schema40::CompatibleUnion(&[(1, &Schema40::Bool), (2, &U64)]);
        const MAYBE_MIXED: Schema40 = Schema40::Union(&[None, Some(&MIXED)]);
        let outer = Schema40::CompatibleUnion(&[(1, &MAYBE_MIXED)]);
        assert_eq!(
            resolve(&outer, &[Index(1), Index(0)]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        assert_eq!(
            resolve(&outer, &[Selector]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        let container = Schema40::Container(&[("a", &U64), ("b", &MAYBE_MIXED)]);
        assert_eq!(
            resolve(&container, &[Field("a")]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        let list = Schema40::List(&Schema40::Vector(&U64, 0), 4);
        assert_eq!(
            resolve(&list, &[Length]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        // The same proof fails to verify for the illegal schema.
        assert_eq!(
            verify_path_40(
                &container,
                &[Field("a")],
                &ZERO_NODE_40,
                &[ZERO_NODE_40],
                &ZERO_NODE_40
            ),
            Err(Merkle40Error::IncompatibleOptions)
        );
    }

    #[test]
    fn list_indices_authenticate_chunks_not_members() {
        use PathStep40::*;
        // An empty `List[uint64, 8]`: two zero chunks under the length mix-in, and length 0.
        let schema = Schema40::List(&U64, 8);
        let empty: [u64; 0] = [];
        let root = list_root_40(&empty, 8).unwrap();
        let chunks_root = super::super::merkleize_basic_40(&empty, Some(2)).unwrap();
        let length = super::super::length_word_40(0);
        // `Index(0)` is chunk 0, node 4: the zero padding there verifies, though no element 0
        // exists.
        assert_eq!(resolve(&schema, &[Index(0)]), Ok(4));
        let proof = [ZERO_NODE_40, length];
        assert_eq!(
            verify_path_40(&schema, &[Index(0)], &ZERO_NODE_40, &proof, &root),
            Ok(true)
        );
        let mut other = ZERO_NODE_40;
        other[0] = 1;
        assert_eq!(
            verify_path_40(&schema, &[Index(0)], &other, &proof, &root),
            Ok(false)
        );
        // The length says there is no element: it is what proves membership.
        assert_eq!(
            verify_path_40(&schema, &[Length], &length, &[chunks_root], &root),
            Ok(true)
        );
        assert_eq!(
            verify_path_40(
                &schema,
                &[Length],
                &super::super::length_word_40(1),
                &[chunks_root],
                &root
            ),
            Ok(false)
        );
        // An empty `ProgressiveList[uint64]` has no window: its chunk tree is the zero chunk, with
        // no node under it, so the zero padding of `Index(0)` does not verify, while the length
        // does.
        let schema = Schema40::ProgressiveList(&U64);
        let root = progressive_list_root_40(&empty).unwrap();
        assert_eq!(resolve(&schema, &[Index(0)]), Ok(4));
        assert_eq!(
            verify_path_40(&schema, &[Index(0)], &ZERO_NODE_40, &proof, &root),
            Ok(false)
        );
        assert_eq!(
            verify_path_40(&schema, &[Length], &length, &[ZERO_NODE_40], &root),
            Ok(true)
        );
    }
}
