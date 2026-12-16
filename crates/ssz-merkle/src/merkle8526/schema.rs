//! The structure of SSZ types, for EIP-8016 compatibility and for typed proof paths.
//!
//! A [`Schema40`] describes a type as far as its Merkle tree and its compatibility need: the
//! kind, the lengths and limits, the field names and the options. [`SszSchema40`] gives the
//! schema of a Rust type as a constant: the basic types here, the `Shake` wrappers in
//! `libssz-types`, and every type of `#[derive(HashTreeRoot40)]`. A schema only borrows
//! `'static` data, so building, copying and checking one never allocates.
//!
//! [`Schema40::validate`] checks that a schema is a legal type, all the way down. A
//! `CompatibleUnion` is only legal when its options are compatible with each other (EIP-8016),
//! so that a field keeps its generalized index whichever option is held. The derived roots call
//! it before hashing anything, and so do the typed proof paths.
//!
//! The functions are written with indexed `while` loops, like the rest of the reference code.

use super::{active_fields_word_40, Merkle40Error};

/// The structure of an SSZ type with `hash=Hasher.shake256_320`.
///
/// `Uint(n)` is the unsigned integer of `n` bytes; `uint8` and `byte` are both `Uint(1)`.
/// `ByteVector(n)` and `ByteList(n)` are the same types as `Vector(Uint(1), n)` and
/// `List(Uint(1), n)`, and compare as such everywhere.
///
/// A `ProgressiveContainer` lists its fields in declaration order, one for each `true` entry of
/// `active_fields`, so the field `k` sits at the position of the `k`-th active entry (EIP-7495).
/// A `Union` lists its options by selector, `None` for the unit option; a `CompatibleUnion` pairs
/// each option with its selector (EIP-8016).
///
/// Every part is a `'static` borrow, so a schema is a constant:
///
/// ```
/// use libssz_merkle::merkle8526::Schema40;
///
/// const UINT64: Schema40 = Schema40::Uint(8);
/// const POINT: Schema40 = Schema40::Container(&[("x", &UINT64), ("y", &UINT64)]);
/// const POINTS: Schema40 = Schema40::List(&POINT, 16);
/// assert_eq!(POINTS.validate(), Ok(()));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Schema40 {
    /// `boolean`.
    Bool,
    /// `uintN` of this many bytes: 1, 2, 4, 8, 16 or 32.
    Uint(usize),
    /// `ByteVector[N]`.
    ByteVector(usize),
    /// `ByteList[N]`.
    ByteList(usize),
    /// `Bitvector[N]`.
    Bitvector(usize),
    /// `Bitlist[N]`.
    Bitlist(usize),
    /// `ProgressiveBitlist` (EIP-7916).
    ProgressiveBitlist,
    /// `Vector[T, N]`.
    Vector(&'static Schema40, usize),
    /// `List[T, N]`.
    List(&'static Schema40, usize),
    /// `ProgressiveList[T]` (EIP-7916).
    ProgressiveList(&'static Schema40),
    /// `Container`: the field names and types, in order.
    Container(&'static [(&'static str, &'static Schema40)]),
    /// `ProgressiveContainer(active_fields)` (EIP-7495).
    ProgressiveContainer {
        /// The `active_fields` configuration.
        active_fields: &'static [bool],
        /// The fields at the active positions, in order.
        fields: &'static [(&'static str, &'static Schema40)],
    },
    /// `Union[...]`: the option of each selector, `None` for the unit option.
    Union(&'static [Option<&'static Schema40>]),
    /// `CompatibleUnion({selector: type})` (EIP-8016).
    CompatibleUnion(&'static [(u8, &'static Schema40)]),
}

/// The [`Schema40`] of a Rust type with a 40-byte root.
///
/// `#[derive(HashTreeRoot40)]` implements it. A handwritten [`super::HashTreeRoot40`] type
/// implements it by hand, and its schema must describe the tree its root is computed over: the
/// compatibility checks and the proof paths trust it.
pub trait SszSchema40 {
    /// The structure of the type.
    const SCHEMA_40: Schema40;
}

/// `uint8`, the element of `ByteVector` and `ByteList`.
static UINT8: Schema40 = Schema40::Uint(1);

/// A vector or a list as its element, its length or limit, and whether it is a list: a byte
/// vector or byte list as one of `uint8`.
pub(crate) fn as_sequence(schema: &Schema40) -> Option<(&Schema40, usize, bool)> {
    match schema {
        Schema40::ByteVector(n) => Some((&UINT8, *n, false)),
        Schema40::ByteList(n) => Some((&UINT8, *n, true)),
        Schema40::Vector(element, n) => Some((*element, *n, false)),
        Schema40::List(element, n) => Some((*element, *n, true)),
        _ => None,
    }
}

/// Whether `active_fields` is a legal EIP-7495 configuration with `field_count` active entries.
pub(crate) fn progressive_layout_ok(active_fields: &[bool], field_count: usize) -> bool {
    if active_fields_word_40(active_fields).is_err() {
        return false;
    }
    let mut active = 0;
    let mut i = 0;
    while i < active_fields.len() {
        if active_fields[i] {
            active += 1;
        }
        i += 1;
    }
    active == field_count
}

/// Whether two field lists have the same names in the same order, and fields of the same type
/// (`equal`) or of compatible types.
fn fields_match(
    a: &[(&'static str, &'static Schema40)],
    b: &[(&'static str, &'static Schema40)],
    equal: bool,
) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].0 != b[i].0 {
            return false;
        }
        let same = if equal {
            equivalent(a[i].1, b[i].1)
        } else {
            compatible(a[i].1, b[i].1)
        };
        if !same {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `a` and `b` are the same type, a byte vector or byte list being the same as the
/// vector or list of `uint8`.
fn equivalent(a: &Schema40, b: &Schema40) -> bool {
    if let (Some((ea, na, la)), Some((eb, nb, lb))) = (as_sequence(a), as_sequence(b)) {
        return la == lb && na == nb && equivalent(ea, eb);
    }
    match (a, b) {
        (Schema40::Bool, Schema40::Bool) => true,
        (Schema40::Uint(x), Schema40::Uint(y)) => x == y,
        (Schema40::Bitvector(x), Schema40::Bitvector(y)) => x == y,
        (Schema40::Bitlist(x), Schema40::Bitlist(y)) => x == y,
        (Schema40::ProgressiveBitlist, Schema40::ProgressiveBitlist) => true,
        (Schema40::ProgressiveList(x), Schema40::ProgressiveList(y)) => equivalent(x, y),
        (Schema40::Container(x), Schema40::Container(y)) => fields_match(x, y, true),
        (
            Schema40::ProgressiveContainer {
                active_fields: af_a,
                fields: f_a,
            },
            Schema40::ProgressiveContainer {
                active_fields: af_b,
                fields: f_b,
            },
        ) => af_a == af_b && fields_match(f_a, f_b, true),
        (Schema40::Union(x), Schema40::Union(y)) => {
            if x.len() != y.len() {
                return false;
            }
            let mut i = 0;
            while i < x.len() {
                let same = match (&x[i], &y[i]) {
                    (None, None) => true,
                    (Some(p), Some(q)) => equivalent(p, q),
                    _ => false,
                };
                if !same {
                    return false;
                }
                i += 1;
            }
            true
        }
        (Schema40::CompatibleUnion(x), Schema40::CompatibleUnion(y)) => {
            // The same selectors, each with the same type; the order is not part of the type.
            if x.len() != y.len() {
                return false;
            }
            let mut i = 0;
            while i < x.len() {
                let mut found = false;
                let mut j = 0;
                while j < y.len() {
                    if x[i].0 == y[j].0 {
                        found = equivalent(x[i].1, y[j].1);
                        break;
                    }
                    j += 1;
                }
                if !found {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// The EIP-8016 rule for two progressive containers: every position active in both holds fields
/// with the same name and compatible types, and no other field name is in both.
fn progressive_compatible(
    af_a: &[bool],
    f_a: &[(&'static str, &'static Schema40)],
    af_b: &[bool],
    f_b: &[(&'static str, &'static Schema40)],
) -> bool {
    if !progressive_layout_ok(af_a, f_a.len()) || !progressive_layout_ok(af_b, f_b.len()) {
        return false;
    }
    // `pa` and `pb` walk the active positions, `ka` and `kb` the fields at them.
    let mut pa = 0;
    let mut ka = 0;
    while pa < af_a.len() {
        if af_a[pa] {
            let mut pb = 0;
            let mut kb = 0;
            while pb < af_b.len() {
                if af_b[pb] {
                    let same_name = f_a[ka].0 == f_b[kb].0;
                    if pa == pb {
                        if !same_name || !compatible(f_a[ka].1, f_b[kb].1) {
                            return false;
                        }
                    } else if same_name {
                        return false;
                    }
                    kb += 1;
                }
                pb += 1;
            }
            ka += 1;
        }
        pa += 1;
    }
    true
}

/// Whether every type in `x` and `y` together is compatible with every other.
fn all_options_compatible(x: &[(u8, &'static Schema40)], y: &[(u8, &'static Schema40)]) -> bool {
    let total = x.len() + y.len();
    let mut i = 0;
    while i < total {
        let a = if i < x.len() {
            x[i].1
        } else {
            y[i - x.len()].1
        };
        let mut j = i + 1;
        while j < total {
            let b = if j < x.len() {
                x[j].1
            } else {
                y[j - x.len()].1
            };
            if !compatible(a, b) {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// EIP-8016 compatibility; see [`Schema40::is_compatible_with`].
fn compatible(a: &Schema40, b: &Schema40) -> bool {
    if let (Some((ea, na, la)), Some((eb, nb, lb))) = (as_sequence(a), as_sequence(b)) {
        return la == lb && na == nb && compatible(ea, eb);
    }
    match (a, b) {
        (Schema40::Bool, Schema40::Bool) => true,
        (Schema40::Uint(x), Schema40::Uint(y)) => x == y,
        (Schema40::Bitvector(x), Schema40::Bitvector(y)) => x == y,
        (Schema40::Bitlist(x), Schema40::Bitlist(y)) => x == y,
        (Schema40::ProgressiveBitlist, Schema40::ProgressiveBitlist) => true,
        (Schema40::ProgressiveList(x), Schema40::ProgressiveList(y)) => compatible(x, y),
        (Schema40::Container(x), Schema40::Container(y)) => fields_match(x, y, false),
        (
            Schema40::ProgressiveContainer {
                active_fields: af_a,
                fields: f_a,
            },
            Schema40::ProgressiveContainer {
                active_fields: af_b,
                fields: f_b,
            },
        ) => progressive_compatible(af_a, f_a, af_b, f_b),
        // EIP-8016 gives ordinary unions no rule of their own: compatible only with themselves.
        (Schema40::Union(_), Schema40::Union(_)) => equivalent(a, b),
        (Schema40::CompatibleUnion(x), Schema40::CompatibleUnion(y)) => {
            !x.is_empty() && !y.is_empty() && all_options_compatible(x, y)
        }
        _ => false,
    }
}

impl Schema40 {
    /// Whether `self` and `other` are compatible (EIP-8016, "Compatible Merkleization"):
    ///
    /// - A type is compatible with itself; `ByteVector[N]` is `Vector[uint8, N]` and
    ///   `ByteList[N]` is `List[uint8, N]`.
    /// - `Bitvector[N]` and `Bitlist[N]` with the same `N`.
    /// - `Vector[T, N]` and `List[T, N]` with compatible `T` and the same `N`;
    ///   `ProgressiveList[T]` with compatible `T`.
    /// - `Container`s with the same field names in the same order and compatible field types.
    /// - `ProgressiveContainer`s whose positions active in both hold fields with the same name
    ///   and compatible types, and which share no other field name.
    /// - `CompatibleUnion`s whose options, across both, are all compatible with each other.
    /// - Nothing else: an ordinary `Union` only with the same `Union`.
    ///
    /// An illegal progressive container (a bad `active_fields`, or fields that do not match it)
    /// is compatible with nothing. The rest of the legality of a type is [`Self::validate`]'s.
    pub fn is_compatible_with(&self, other: &Schema40) -> bool {
        compatible(self, other)
    }

    /// Checks that `self` is a legal type, and so is every type inside it.
    ///
    /// - `Uint(n)`: `n` is 1, 2, 4, 8, 16 or 32.
    /// - `ByteVector(n)`, `Bitvector(n)`, `Vector(_, n)`: `n > 0`.
    /// - `Container`: at least one field, and no field name twice.
    /// - `ProgressiveContainer`: a legal `active_fields` (1 to 256 entries, the last `true`)
    ///   with one `true` entry per field, so at least one field, and no field name twice.
    /// - `Union`: 1 to 128 options, `None` only as the first and not alone.
    /// - `CompatibleUnion`: at least one option, selectors in `1..=127` and each given once,
    ///   and every option compatible with every other and with itself
    ///   ([`Self::is_compatible_with`]).
    ///
    /// A type is checked before the types inside it, which are checked before the compatibility
    /// of the options of a `CompatibleUnion`.
    /// [`Merkle40Error::InvalidSelector`] for a `CompatibleUnion` selector outside `1..=127`,
    /// [`Merkle40Error::IncompatibleOptions`] for two options that are not compatible, and
    /// [`Merkle40Error::InvalidDeclaration`] for anything else.
    pub fn validate(&self) -> Result<(), Merkle40Error> {
        match self {
            Schema40::Bool
            | Schema40::ByteList(_)
            | Schema40::Bitlist(_)
            | Schema40::ProgressiveBitlist => Ok(()),
            Schema40::Uint(size) => match size {
                1 | 2 | 4 | 8 | 16 | 32 => Ok(()),
                _ => Err(Merkle40Error::InvalidDeclaration),
            },
            Schema40::ByteVector(n) | Schema40::Bitvector(n) => {
                if *n == 0 {
                    return Err(Merkle40Error::InvalidDeclaration);
                }
                Ok(())
            }
            Schema40::Vector(element, n) => {
                if *n == 0 {
                    return Err(Merkle40Error::InvalidDeclaration);
                }
                element.validate()
            }
            Schema40::List(element, _) | Schema40::ProgressiveList(element) => element.validate(),
            Schema40::Container(fields) => {
                if fields.is_empty() {
                    return Err(Merkle40Error::InvalidDeclaration);
                }
                validate_fields(fields)
            }
            Schema40::ProgressiveContainer {
                active_fields,
                fields,
            } => {
                // A legal `active_fields` ends with `true`, so the layout has at least one field.
                if !progressive_layout_ok(active_fields, fields.len()) {
                    return Err(Merkle40Error::InvalidDeclaration);
                }
                validate_fields(fields)
            }
            Schema40::Union(options) => validate_union(options),
            Schema40::CompatibleUnion(options) => validate_compatible_union(options),
        }
    }
}

/// Checks the fields of a container: no name twice, then each type.
fn validate_fields(fields: &[(&'static str, &'static Schema40)]) -> Result<(), Merkle40Error> {
    let mut i = 0;
    while i < fields.len() {
        let mut j = 0;
        while j < i {
            if fields[j].0 == fields[i].0 {
                return Err(Merkle40Error::InvalidDeclaration);
            }
            j += 1;
        }
        i += 1;
    }
    let mut i = 0;
    while i < fields.len() {
        fields[i].1.validate()?;
        i += 1;
    }
    Ok(())
}

/// Checks the options of a `Union`: 1 to 128, `None` only first and not alone, then each type.
fn validate_union(options: &[Option<&'static Schema40>]) -> Result<(), Merkle40Error> {
    if options.is_empty() || options.len() > 128 {
        return Err(Merkle40Error::InvalidDeclaration);
    }
    if options.len() == 1 && options[0].is_none() {
        return Err(Merkle40Error::InvalidDeclaration);
    }
    let mut i = 1;
    while i < options.len() {
        if options[i].is_none() {
            return Err(Merkle40Error::InvalidDeclaration);
        }
        i += 1;
    }
    let mut i = 0;
    while i < options.len() {
        if let Some(option) = options[i] {
            option.validate()?;
        }
        i += 1;
    }
    Ok(())
}

/// Checks the options of a `CompatibleUnion` (EIP-8016): at least one, selectors in `1..=127`
/// and each given once, then each type, then every option compatible with every other and with
/// itself.
fn validate_compatible_union(options: &[(u8, &'static Schema40)]) -> Result<(), Merkle40Error> {
    if options.is_empty() {
        return Err(Merkle40Error::InvalidDeclaration);
    }
    let mut i = 0;
    while i < options.len() {
        let selector = options[i].0;
        if selector == 0 || selector > 127 {
            return Err(Merkle40Error::InvalidSelector);
        }
        let mut j = 0;
        while j < i {
            if options[j].0 == selector {
                return Err(Merkle40Error::InvalidDeclaration);
            }
            j += 1;
        }
        i += 1;
    }
    let mut i = 0;
    while i < options.len() {
        options[i].1.validate()?;
        i += 1;
    }
    let mut i = 0;
    while i < options.len() {
        let mut j = i;
        while j < options.len() {
            if !options[i].1.is_compatible_with(options[j].1) {
                return Err(Merkle40Error::IncompatibleOptions);
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pc(
        active_fields: &'static [bool],
        fields: &'static [(&'static str, &'static Schema40)],
    ) -> Schema40 {
        Schema40::ProgressiveContainer {
            active_fields,
            fields,
        }
    }

    fn compatible_union(options: &'static [(u8, &'static Schema40)]) -> Result<(), Merkle40Error> {
        Schema40::CompatibleUnion(options).validate()
    }

    const U8: Schema40 = Schema40::Uint(1);
    const U64: Schema40 = Schema40::Uint(8);
    const ONE: Schema40 = Schema40::ProgressiveContainer {
        active_fields: &[true],
        fields: &[("a", &U64)],
    };
    const TWO: Schema40 = Schema40::ProgressiveContainer {
        active_fields: &[true, true],
        fields: &[("a", &U64), ("b", &U64)],
    };
    /// A name used twice in one progressive container.
    const TWICE: Schema40 = Schema40::ProgressiveContainer {
        active_fields: &[true, true],
        fields: &[("a", &U64), ("a", &U64)],
    };

    #[test]
    fn byte_sequences_are_vectors_and_lists_of_uint8() {
        assert!(Schema40::ByteVector(32).is_compatible_with(&Schema40::Vector(&U8, 32)));
        assert!(Schema40::Vector(&U8, 32).is_compatible_with(&Schema40::ByteVector(32)));
        assert!(Schema40::ByteList(9).is_compatible_with(&Schema40::List(&U8, 9)));
        assert!(!Schema40::ByteVector(32).is_compatible_with(&Schema40::Vector(&U8, 31)));
        assert!(!Schema40::ByteVector(32).is_compatible_with(&Schema40::List(&U8, 32)));
        assert!(!Schema40::ByteList(9).is_compatible_with(&Schema40::List(&Schema40::Uint(2), 9)));
        // Inside other types too.
        let a = Schema40::Container(&[("x", &Schema40::ByteVector(4))]);
        let b = Schema40::Container(&[("x", &Schema40::Vector(&U8, 4))]);
        assert!(a.is_compatible_with(&b));
        let a = Schema40::Union(&[None, Some(&Schema40::ByteVector(1))]);
        let b = Schema40::Union(&[None, Some(&Schema40::Vector(&U8, 1))]);
        assert!(a.is_compatible_with(&b));
        let a = Schema40::Vector(&Schema40::ByteList(3), 2);
        let b = Schema40::Vector(&Schema40::List(&U8, 3), 2);
        assert!(a.is_compatible_with(&b));
    }

    #[test]
    fn basic_and_sequence_rules() {
        const SMALL: Schema40 = Schema40::ProgressiveContainer {
            active_fields: &[true],
            fields: &[("x", &U64)],
        };
        const LARGE: Schema40 = Schema40::ProgressiveContainer {
            active_fields: &[true, true],
            fields: &[("x", &U64), ("y", &U8)],
        };
        assert!(Schema40::Bool.is_compatible_with(&Schema40::Bool));
        assert!(!Schema40::Bool.is_compatible_with(&U8));
        assert!(!U8.is_compatible_with(&U64));
        assert!(Schema40::Bitvector(5).is_compatible_with(&Schema40::Bitvector(5)));
        assert!(!Schema40::Bitvector(5).is_compatible_with(&Schema40::Bitlist(5)));
        assert!(!Schema40::Bitlist(5).is_compatible_with(&Schema40::Bitlist(6)));
        assert!(Schema40::ProgressiveBitlist.is_compatible_with(&Schema40::ProgressiveBitlist));
        assert!(!Schema40::List(&U64, 4).is_compatible_with(&Schema40::List(&U64, 5)));
        assert!(!Schema40::List(&U64, 4).is_compatible_with(&Schema40::Vector(&U64, 4)));
        assert!(Schema40::ProgressiveList(&SMALL)
            .is_compatible_with(&Schema40::ProgressiveList(&LARGE)));
        assert!(Schema40::List(&SMALL, 3).is_compatible_with(&Schema40::List(&LARGE, 3)));
        assert!(!U64.is_compatible_with(&SMALL));
    }

    #[test]
    fn containers_need_the_same_names_in_order() {
        let a = Schema40::Container(&[("x", &U64), ("y", &U8)]);
        assert!(a.is_compatible_with(&a));
        let swapped = Schema40::Container(&[("y", &U8), ("x", &U64)]);
        assert!(!a.is_compatible_with(&swapped));
        let renamed = Schema40::Container(&[("x", &U64), ("z", &U8)]);
        assert!(!a.is_compatible_with(&renamed));
        let shorter = Schema40::Container(&[("x", &U64)]);
        assert!(!a.is_compatible_with(&shorter));
    }

    #[test]
    fn progressive_containers() {
        let gap = pc(&[true, false, true], &[("a", &U64), ("c", &U8)]);
        assert!(ONE.is_compatible_with(&TWO));
        assert!(TWO.is_compatible_with(&gap));
        // A shared position with another name or an incompatible type.
        let renamed = pc(&[true], &[("z", &U64)]);
        assert!(!ONE.is_compatible_with(&renamed));
        let retyped = pc(&[true], &[("a", &U8)]);
        assert!(!ONE.is_compatible_with(&retyped));
        // The same name at two positions, with no position active in both.
        let moved = pc(&[false, true], &[("a", &U64)]);
        assert!(!ONE.is_compatible_with(&moved));
        assert!(!moved.is_compatible_with(&ONE));
        // A name used twice in one container is not compatible even with itself.
        assert!(!TWICE.is_compatible_with(&TWICE));
        // Illegal layouts.
        let short = pc(&[true, true], &[("a", &U64)]);
        assert!(!short.is_compatible_with(&short));
        let trailing = pc(&[true, false], &[("a", &U64)]);
        assert!(!trailing.is_compatible_with(&trailing));
        // A progressive container is not a container.
        let plain = Schema40::Container(&[("a", &U64)]);
        assert!(!plain.is_compatible_with(&ONE));
    }

    #[test]
    fn unions() {
        // Ordinary unions only with the same union, even over compatible types.
        let u1 = Schema40::Union(&[None, Some(&ONE)]);
        let u2 = Schema40::Union(&[None, Some(&TWO)]);
        assert!(u1.is_compatible_with(&u1));
        assert!(!u1.is_compatible_with(&u2));
        assert!(!u1.is_compatible_with(&Schema40::Union(&[Some(&ONE)])));
        // Compatible unions when every option across both is compatible with every other.
        let c1 = Schema40::CompatibleUnion(&[(1, &ONE)]);
        let c2 = Schema40::CompatibleUnion(&[(2, &TWO)]);
        assert!(c1.is_compatible_with(&c2));
        let c3 = Schema40::CompatibleUnion(&[(1, &Schema40::Bool)]);
        let c4 = Schema40::CompatibleUnion(&[(2, &U64)]);
        assert!(!c3.is_compatible_with(&c4));
        assert!(!c3.is_compatible_with(&Schema40::CompatibleUnion(&[])));
        assert!(!c1.is_compatible_with(&u1));
    }

    #[test]
    fn compatible_union_options_are_validated() {
        const NESTED_BOOL: Schema40 = Schema40::CompatibleUnion(&[(1, &Schema40::Bool)]);
        const NESTED_U64: Schema40 = Schema40::CompatibleUnion(&[(2, &U64)]);
        const MOVED: Schema40 = Schema40::ProgressiveContainer {
            active_fields: &[false, true],
            fields: &[("a", &U64)],
        };
        assert_eq!(compatible_union(&[(1, &ONE), (2, &TWO)]), Ok(()));
        assert_eq!(
            compatible_union(&[
                (1, &Schema40::ByteVector(32)),
                (2, &Schema40::Vector(&U8, 32))
            ]),
            Ok(())
        );
        assert_eq!(
            compatible_union(&[(1, &U64), (2, &TWO)]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        assert_eq!(compatible_union(&[(1, &NESTED_BOOL)]), Ok(()));
        assert_eq!(
            compatible_union(&[(1, &NESTED_BOOL), (2, &NESTED_U64)]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        assert_eq!(
            compatible_union(&[(1, &ONE), (2, &MOVED)]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        // An option with a name twice is not compatible with itself, but it is no legal type in
        // the first place, which is checked first.
        assert_eq!(
            compatible_union(&[(1, &TWICE)]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            compatible_union(&[
                (1, &Schema40::Union(&[None, Some(&Schema40::ByteVector(1))])),
                (
                    2,
                    &Schema40::Union(&[None, Some(&Schema40::Vector(&U8, 1))])
                ),
            ]),
            Ok(())
        );
        assert_eq!(
            compatible_union(&[]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            compatible_union(&[(3, &U64), (3, &U64)]),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            compatible_union(&[(0, &U64)]),
            Err(Merkle40Error::InvalidSelector)
        );
        assert_eq!(
            compatible_union(&[(128, &U64)]),
            Err(Merkle40Error::InvalidSelector)
        );
    }

    #[test]
    fn basic_and_sequence_types_are_validated() {
        assert_eq!(Schema40::Bool.validate(), Ok(()));
        for size in [1, 2, 4, 8, 16, 32] {
            assert_eq!(Schema40::Uint(size).validate(), Ok(()));
        }
        for size in [0, 3, 40, 64] {
            assert_eq!(
                Schema40::Uint(size).validate(),
                Err(Merkle40Error::InvalidDeclaration)
            );
        }
        // Zero-length vectors are illegal; lists of limit 0 are not.
        for zero in [
            Schema40::ByteVector(0),
            Schema40::Bitvector(0),
            Schema40::Vector(&U64, 0),
        ] {
            assert_eq!(zero.validate(), Err(Merkle40Error::InvalidDeclaration));
        }
        for legal in [
            Schema40::ByteVector(1),
            Schema40::Bitvector(1),
            Schema40::Vector(&U64, 1),
            Schema40::ByteList(0),
            Schema40::Bitlist(0),
            Schema40::List(&U64, 0),
            Schema40::ProgressiveBitlist,
            Schema40::ProgressiveList(&U64),
        ] {
            assert_eq!(legal.validate(), Ok(()));
        }
    }

    #[test]
    fn containers_and_unions_are_validated() {
        assert_eq!(
            Schema40::Container(&[]).validate(),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            Schema40::Container(&[("a", &U64), ("b", &U8), ("a", &U8)]).validate(),
            Err(Merkle40Error::InvalidDeclaration)
        );
        assert_eq!(
            Schema40::Container(&[("a", &U64), ("b", &U8)]).validate(),
            Ok(())
        );
        assert_eq!(ONE.validate(), Ok(()));
        assert_eq!(
            pc(&[true, false, true], &[("a", &U64), ("c", &U8)]).validate(),
            Ok(())
        );
        for illegal in [
            pc(&[], &[]),
            pc(&[true, false], &[("a", &U64)]),
            pc(&[true, true], &[("a", &U64)]),
            pc(&[true], &[("a", &U64), ("b", &U64)]),
            pc(&[true; 257], &[("a", &U64); 257]),
            TWICE,
        ] {
            assert_eq!(illegal.validate(), Err(Merkle40Error::InvalidDeclaration));
        }
        for illegal in [
            Schema40::Union(&[]),
            Schema40::Union(&[None]),
            Schema40::Union(&[Some(&U64), None]),
            Schema40::Union(&[None, Some(&U64), None]),
            Schema40::Union(&[Some(&U64); 129]),
        ] {
            assert_eq!(illegal.validate(), Err(Merkle40Error::InvalidDeclaration));
        }
        for legal in [
            Schema40::Union(&[Some(&U64)]),
            Schema40::Union(&[None, Some(&U64)]),
            Schema40::Union(&[Some(&U64); 128]),
        ] {
            assert_eq!(legal.validate(), Ok(()));
        }
    }

    #[test]
    fn validation_reaches_every_type_inside() {
        const BAD: Schema40 = Schema40::Bitvector(0);
        for schema in [
            Schema40::Vector(&BAD, 1),
            Schema40::List(&BAD, 4),
            Schema40::ProgressiveList(&BAD),
            Schema40::Container(&[("a", &U64), ("b", &BAD)]),
            pc(&[true, false, true], &[("a", &U64), ("b", &BAD)]),
            Schema40::Union(&[None, Some(&U64), Some(&BAD)]),
            Schema40::CompatibleUnion(&[(1, &BAD)]),
            Schema40::List(&Schema40::Container(&[("a", &Schema40::List(&BAD, 1))]), 1),
        ] {
            assert_eq!(schema.validate(), Err(Merkle40Error::InvalidDeclaration));
        }
        // An illegal compatible union behind the `None` option of a union, itself the only
        // option of a compatible union: no value of the outer union holds it, yet the type is
        // illegal.
        const MIXED: Schema40 = Schema40::CompatibleUnion(&[(1, &Schema40::Bool), (2, &U64)]);
        const MAYBE_MIXED: Schema40 = Schema40::Union(&[None, Some(&MIXED)]);
        assert_eq!(MIXED.validate(), Err(Merkle40Error::IncompatibleOptions));
        assert_eq!(
            MAYBE_MIXED.validate(),
            Err(Merkle40Error::IncompatibleOptions)
        );
        assert_eq!(
            compatible_union(&[(1, &MAYBE_MIXED)]),
            Err(Merkle40Error::IncompatibleOptions)
        );
        assert_eq!(
            Schema40::List(&MAYBE_MIXED, 4).validate(),
            Err(Merkle40Error::IncompatibleOptions)
        );
    }
}
