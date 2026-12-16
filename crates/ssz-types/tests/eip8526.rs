//! EIP-8526 SHAKE256/320 roots of the `Shake` types and of `#[derive(HashTreeRoot40)]`: the
//! extended vectors X01 to X14 of EthLib's tests, and the serialization, which `Shake` keeps.

#![cfg(feature = "eip8526")]

use libssz::{SszDecode, SszEncode};
use libssz_derive::{SszDecode, SszEncode};
use libssz_merkle::merkle8526::{
    get_helper_indices, list_root_40, merkleize_40, resolve_path_40, shake256_pair_40,
    verify_merkle_multiproof_with_selectors_40, verify_merkle_proof_40,
    verify_merkle_proof_with_selectors_40, verify_path_40, Composite, Element40, Merkle40Error,
    Node40, PathStep40, Schema40, SelectorClaim40, SszSchema40, Uint256, ZERO_NODE_40,
};
use libssz_types::eip8526::{
    HashTreeRoot40, Shake, ShakeBitlist, ShakeBitvector, ShakeBytes, ShakeList,
    ShakeProgressiveBitlist, ShakeProgressiveList, ShakeRoot, ShakeVector,
};
use libssz_types::{ProgressiveBitlist, SszBitlist, SszBitvector, SszList, SszVector};

fn h(l: &Node40, r: &Node40) -> Node40 {
    shake256_pair_40(l, r)
}

/// `value` as a 40-byte little-endian word: a padded basic value, a length or a selector.
fn word(value: u128) -> Node40 {
    let mut node = ZERO_NODE_40;
    node[..16].copy_from_slice(&value.to_le_bytes());
    node
}

fn chunk(bytes: &[u8]) -> Node40 {
    let mut node = ZERO_NODE_40;
    node[..bytes.len()].copy_from_slice(bytes);
    node
}

fn z1() -> Node40 {
    h(&ZERO_NODE_40, &ZERO_NODE_40)
}

#[test]
fn x01_bool() {
    assert_eq!(true.hash_tree_root_40(), Ok(word(1)));
}

#[test]
fn x02_byte_list_80() {
    let raw: Vec<u8> = (1..=41).collect();
    let list: ShakeList<u8, 80> = Shake(SszList::try_from(raw.clone()).unwrap());
    let expected = h(&h(&chunk(&raw[..40]), &chunk(&raw[40..])), &word(41));
    assert_eq!(list.hash_tree_root_40(), Ok(expected));
}

#[test]
fn x03_x04_vectors_of_uint16_and_uint32() {
    let xs: Vec<u16> = (1..=21).collect();
    let c0: Vec<u8> = xs[..20].iter().flat_map(|x| x.to_le_bytes()).collect();
    let vector: ShakeVector<u16, 21> = Shake(SszVector::try_from(xs).unwrap());
    assert_eq!(
        vector.hash_tree_root_40(),
        Ok(h(&chunk(&c0), &chunk(&21u16.to_le_bytes())))
    );
    let xs: Vec<u32> = (1..=11).collect();
    let c0: Vec<u8> = xs[..10].iter().flat_map(|x| x.to_le_bytes()).collect();
    let vector: ShakeVector<u32, 11> = Shake(SszVector::try_from(xs).unwrap());
    assert_eq!(
        vector.hash_tree_root_40(),
        Ok(h(&chunk(&c0), &chunk(&11u32.to_le_bytes())))
    );
}

#[test]
fn x05_vector_of_uint256() {
    let mut one = [0u8; 32];
    one[0] = 1;
    let mut two = [0u8; 32];
    two[0] = 2;
    let vector: ShakeVector<Uint256, 2> =
        Shake(SszVector::try_from(vec![Uint256(one), Uint256(two)]).unwrap());
    assert_eq!(
        vector.hash_tree_root_40(),
        Ok(h(&chunk(&one), &chunk(&two)))
    );
}

/// 321 bits, set at 0 and 320.
fn bits_321() -> Vec<bool> {
    (0..321).map(|i| i == 0 || i == 320).collect()
}

/// The progressive bitlist of `bits`.
fn progressive_bits(bits: &[bool]) -> ProgressiveBitlist {
    let mut list = ProgressiveBitlist::new();
    for &bit in bits {
        list.push(bit);
    }
    list
}

#[test]
fn x06_bitlist_641() {
    let bits = bits_321();
    let list: ShakeBitlist<641> = Shake(SszBitlist::try_from(bits.clone()).unwrap());
    let b = word(1);
    let expected = h(&h(&h(&b, &b), &z1()), &word(321));
    assert_eq!(list.hash_tree_root_40(), Ok(expected));
}

#[test]
fn x07_progressive_bitlist() {
    let bits = bits_321();
    let list: ShakeProgressiveBitlist = Shake(progressive_bits(&bits));
    let b = word(1);
    let right = h(&h(&h(&b, &ZERO_NODE_40), &z1()), &ZERO_NODE_40);
    assert_eq!(list.hash_tree_root_40(), Ok(h(&h(&b, &right), &word(321))));
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0, 1])]
struct X08 {
    a: u64,
    b: u64,
}

#[test]
fn x08_progressive_container() {
    let fa = word(7);
    let fb = word(9);
    let inner = h(&h(&h(&ZERO_NODE_40, &fb), &z1()), &ZERO_NODE_40);
    let expected = h(&h(&fa, &inner), &word(0b101));
    assert_eq!(X08 { a: 7, b: 9 }.hash_tree_root_40(), Ok(expected));
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1])]
struct X09One {
    a: u64,
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 1])]
struct X09Two {
    a: u64,
    b: u64,
}

#[derive(HashTreeRoot40, SszEncode, SszDecode, Debug, PartialEq)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum X09 {
    #[ssz(selector = 1)]
    One(X09OneCodec),
    #[ssz(selector = 2)]
    Two(X09TwoCodec),
}

/// [`X09One`] with the codec, to check the encoding of a compatible union.
#[derive(HashTreeRoot40, SszEncode, SszDecode, Debug, PartialEq)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1])]
struct X09OneCodec {
    a: u64,
}

/// [`X09Two`] with the codec, to check the encoding of a compatible union.
#[derive(HashTreeRoot40, SszEncode, SszDecode, Debug, PartialEq)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 1])]
struct X09TwoCodec {
    a: u64,
    b: u64,
}

/// A `uint64` and a progressive container are not compatible (EIP-8016): the union is illegal,
/// and none of its values has a root.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum X09Mixed {
    #[ssz(selector = 1)]
    One(u64),
    #[ssz(selector = 2)]
    Two(X09TwoCodec),
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum X09Union {
    #[ssz(selector = 1)]
    One(X09One),
    #[ssz(selector = 2)]
    Two(X09Two),
}

#[test]
fn x09_compatible_union() {
    let fa = word(7);
    let fb = word(9);
    let inner = h(&h(&h(&fb, &ZERO_NODE_40), &z1()), &ZERO_NODE_40);
    let option = h(&h(&fa, &inner), &word(0b11));
    assert_eq!(
        X09Union::Two(X09Two { a: 7, b: 9 }).hash_tree_root_40(),
        Ok(h(&option, &word(2)))
    );
    assert_eq!(
        X09Union::One(X09One { a: 7 }).hash_tree_root_40(),
        Ok(h(&h(&h(&fa, &ZERO_NODE_40), &word(1)), &word(1)))
    );
    // The selector goes first on the wire, then the option, and decodes back.
    let value = X09::Two(X09TwoCodec { a: 7, b: 9 });
    let bytes = value.to_ssz();
    assert_eq!(bytes[0], 2);
    assert_eq!(&bytes[1..9], &7u64.to_le_bytes());
    assert_eq!(X09::from_ssz_bytes(&bytes), Ok(value));
    assert!(X09::from_ssz_bytes(&[3, 0, 0, 0, 0, 0, 0, 0, 0]).is_err());
    assert_eq!(
        X09::One(X09OneCodec { a: 5 }).hash_tree_root_40(),
        Ok(h(&h(&h(&word(5), &ZERO_NODE_40), &word(1)), &word(1)))
    );
}

#[test]
fn incompatible_options_have_no_root() {
    assert_eq!(
        X09Mixed::One(5).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        X09Mixed::Two(X09TwoCodec { a: 7, b: 9 }).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        X09Mixed::SCHEMA_40.validate(),
        Err(Merkle40Error::IncompatibleOptions)
    );
}

/// `CompatibleUnion({1: bool, 2: uint64})`: illegal.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum BadCompatibleUnion {
    #[ssz(selector = 1)]
    A(bool),
    #[ssz(selector = 2)]
    B(u64),
}

/// `Union[None, BadCompatibleUnion]`: illegal, though its `None` value holds no compatible union.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum MaybeBad {
    None,
    Bad(BadCompatibleUnion),
}

/// `CompatibleUnion({1: Union[None, BadCompatibleUnion]})`: its only option is compatible with
/// itself, but is no legal type.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum OnlyMaybeBad {
    #[ssz(selector = 1)]
    Only(MaybeBad),
}

/// The illegal union as the element type of a list, which holds none of its values when empty;
/// the other field is legal.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0, 1])]
struct HoldsBad {
    x: u64,
    bad: ShakeList<BadCompatibleUnion, 4>,
}

#[test]
fn illegal_unions_behind_none_have_no_root() {
    // The `None` value never hashes the compatible union, and the outer union's only option is
    // compatible with itself: only the validation of the whole type refuses them.
    assert_eq!(
        MaybeBad::None.hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        OnlyMaybeBad::Only(MaybeBad::None).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        OnlyMaybeBad::Only(MaybeBad::Bad(BadCompatibleUnion::A(true))).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        BadCompatibleUnion::B(1).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        OnlyMaybeBad::SCHEMA_40.validate(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    // No field root of an empty list of it fails: only the validation of the container refuses
    // it.
    let holder = HoldsBad {
        x: 1,
        bad: Shake(SszList::new()),
    };
    assert_eq!(
        holder.hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    // No proof path into the type either, even one that stays away from the illegal union.
    use PathStep40::*;
    assert_eq!(
        resolve_path_40(&OnlyMaybeBad::SCHEMA_40, &[Index(1), Index(0)]),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        resolve_path_40(&OnlyMaybeBad::SCHEMA_40, &[Selector]),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        resolve_path_40(&HoldsBad::SCHEMA_40, &[Field("x")]),
        Err(Merkle40Error::IncompatibleOptions)
    );
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum NestedBool {
    #[ssz(selector = 1)]
    A(bool),
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum NestedU64 {
    #[ssz(selector = 2)]
    B(u64),
}

/// `CompatibleUnion({1: bool})` and `CompatibleUnion({2: uint64})` are not compatible: every
/// option of the one would have to be compatible with every option of the other.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum NestedMix {
    #[ssz(selector = 1)]
    A(NestedBool),
    #[ssz(selector = 2)]
    B(NestedU64),
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1])]
struct AtPosition0 {
    x: u64,
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [0, 1])]
struct AtPosition1 {
    x: u64,
}

/// The field `x` at position 0 in one option and 1 in the other: they share no active position,
/// but a name may not move.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum Moved {
    #[ssz(selector = 1)]
    A(AtPosition0),
    #[ssz(selector = 2)]
    B(AtPosition1),
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum MaybeBytes {
    None,
    Bytes(ShakeBytes<1>),
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum MaybeVector {
    None,
    Vector(ShakeVector<u8, 1>),
}

/// `Union[None, ByteVector[1]]` and `Union[None, Vector[uint8, 1]]` are the same type.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum Aliased {
    #[ssz(selector = 1)]
    A(MaybeBytes),
    #[ssz(selector = 2)]
    B(MaybeVector),
}

#[test]
fn compatibility_of_nested_unions_and_moved_fields() {
    assert!(NestedBool::A(true).hash_tree_root_40().is_ok());
    assert!(NestedU64::B(1).hash_tree_root_40().is_ok());
    assert_eq!(
        NestedMix::A(NestedBool::A(true)).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        NestedMix::B(NestedU64::B(1)).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert!(AtPosition0 { x: 1 }.hash_tree_root_40().is_ok());
    assert_eq!(
        Moved::A(AtPosition0 { x: 1 }).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        Moved::B(AtPosition1 { x: 1 }).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    let bytes = MaybeBytes::Bytes(Shake([7]));
    let vector = MaybeVector::Vector(Shake(SszVector::try_from(vec![7u8]).unwrap()));
    assert_eq!(bytes.hash_tree_root_40(), vector.hash_tree_root_40());
    assert_eq!(
        Aliased::A(bytes).hash_tree_root_40(),
        Ok(h(&h(&word(7), &word(1)), &word(1)))
    );
    assert_eq!(
        Aliased::B(vector).hash_tree_root_40(),
        Ok(h(&h(&word(7), &word(1)), &word(2)))
    );
    assert_eq!(
        Aliased::A(MaybeBytes::None).hash_tree_root_40(),
        Ok(h(&h(&ZERO_NODE_40, &word(0)), &word(1)))
    );
    assert_eq!(
        Aliased::B(MaybeVector::None).hash_tree_root_40(),
        Ok(h(&h(&ZERO_NODE_40, &word(0)), &word(2)))
    );
}

#[test]
fn derived_schemas() {
    const TWO: Schema40 = Schema40::ProgressiveContainer {
        active_fields: &[true, true],
        fields: &[("a", &Schema40::Uint(8)), ("b", &Schema40::Uint(8))],
    };
    assert_eq!(X09Two::SCHEMA_40, TWO);
    assert_eq!(
        X09Union::SCHEMA_40,
        Schema40::CompatibleUnion(&[
            (
                1,
                &Schema40::ProgressiveContainer {
                    active_fields: &[true],
                    fields: &[("a", &Schema40::Uint(8))],
                }
            ),
            (2, &TWO),
        ])
    );
    assert_eq!(
        X10::SCHEMA_40,
        Schema40::Union(&[None, Some(&Schema40::Uint(2))])
    );
    assert_eq!(
        Block::SCHEMA_40,
        Schema40::Container(&[
            ("slot", &Schema40::Uint(8)),
            ("parent", &Schema40::ByteVector(40)),
            ("items", &Schema40::List(&Schema40::Uint(4), 16)),
        ])
    );
    assert_eq!(
        ShakeProgressiveList::<ShakeBitvector<5>>::SCHEMA_40,
        Schema40::ProgressiveList(&Schema40::Bitvector(5))
    );
    assert_eq!(
        <(ShakeBitlist<3>, ShakeProgressiveBitlist)>::schemas(),
        (Schema40::Bitlist(3), Schema40::ProgressiveBitlist)
    );
}

/// The schemas of two types at once.
trait Schemas {
    fn schemas() -> (Schema40, Schema40);
}

impl<A: SszSchema40, B: SszSchema40> Schemas for (A, B) {
    fn schemas() -> (Schema40, Schema40) {
        (A::SCHEMA_40, B::SCHEMA_40)
    }
}

/// A generic container: its schema is a constant of each instance.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320")]
struct GenericContainer<T: Element40 + SszSchema40, const N: usize> {
    items: ShakeList<T, N>,
    last: T,
}

/// A generic progressive container, with a gap.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0, 1])]
struct GenericProgressive<T: Element40 + SszSchema40> {
    a: T,
    c: ShakeVector<T, 2>,
}

/// `Union[None, T]`.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum GenericUnion<T: Element40 + SszSchema40> {
    None,
    Some(T),
}

/// `CompatibleUnion({1: A, 2: B})`, legal or not depending on `A` and `B`.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum GenericCompatible<A: Element40 + SszSchema40, B: Element40 + SszSchema40> {
    #[ssz(selector = 1)]
    A(A),
    #[ssz(selector = 2)]
    B(B),
}

#[test]
fn generic_derived_schemas_are_constants() {
    assert_eq!(
        GenericContainer::<u64, 4>::SCHEMA_40,
        Schema40::Container(&[
            ("items", &Schema40::List(&Schema40::Uint(8), 4)),
            ("last", &Schema40::Uint(8)),
        ])
    );
    let container = GenericContainer::<u64, 4> {
        items: Shake(SszList::try_from(vec![1u64, 2]).unwrap()),
        last: 5,
    };
    let items = list_root_40(&[1u64, 2], 4).unwrap();
    assert_eq!(container.hash_tree_root_40(), Ok(h(&items, &word(5))));

    assert_eq!(
        GenericProgressive::<ShakeBytes<4>>::SCHEMA_40,
        Schema40::ProgressiveContainer {
            active_fields: &[true, false, true],
            fields: &[
                ("a", &Schema40::ByteVector(4)),
                ("c", &Schema40::Vector(&Schema40::ByteVector(4), 2)),
            ],
        }
    );
    let progressive = GenericProgressive::<ShakeBytes<4>> {
        a: Shake([1; 4]),
        c: Shake(SszVector::try_from(vec![Shake([2; 4]), Shake([3; 4])]).unwrap()),
    };
    assert!(progressive.hash_tree_root_40().is_ok());

    assert_eq!(
        GenericUnion::<ShakeList<u16, 3>>::SCHEMA_40,
        Schema40::Union(&[None, Some(&Schema40::List(&Schema40::Uint(2), 3))])
    );
    assert_eq!(
        GenericUnion::<ShakeList<u16, 3>>::None.hash_tree_root_40(),
        Ok(h(&ZERO_NODE_40, &word(0)))
    );
    let list = list_root_40(&[9u16], 3).unwrap();
    assert_eq!(
        GenericUnion::<ShakeList<u16, 3>>::Some(Shake(SszList::try_from(vec![9u16]).unwrap()))
            .hash_tree_root_40(),
        Ok(h(&list, &word(1)))
    );

    // `ByteVector[32]` and `Vector[uint8, 32]` are the same type: a legal union.
    type Same = GenericCompatible<ShakeBytes<32>, ShakeVector<u8, 32>>;
    assert_eq!(
        Same::SCHEMA_40,
        Schema40::CompatibleUnion(&[
            (1, &Schema40::ByteVector(32)),
            (2, &Schema40::Vector(&Schema40::Uint(1), 32)),
        ])
    );
    let bytes = Same::A(Shake([7; 32])).hash_tree_root_40().unwrap();
    let vector = Same::B(Shake(SszVector::try_from(vec![7u8; 32]).unwrap()))
        .hash_tree_root_40()
        .unwrap();
    assert_eq!(bytes, h(&chunk(&[7; 32]), &word(1)));
    assert_eq!(vector, h(&chunk(&[7; 32]), &word(2)));
    // Another instance of the same generic union is illegal, also behind a `None`.
    assert_eq!(
        GenericCompatible::<bool, u64>::A(true).hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
    assert_eq!(
        GenericUnion::<GenericCompatible<bool, u64>>::None.hash_tree_root_40(),
        Err(Merkle40Error::IncompatibleOptions)
    );
}

#[derive(HashTreeRoot40, SszEncode, SszDecode, Debug, PartialEq)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum X10 {
    None,
    Some(u16),
}

#[test]
fn x10_union() {
    assert_eq!(
        X10::None.hash_tree_root_40(),
        Ok(h(&ZERO_NODE_40, &word(0)))
    );
    assert_eq!(
        X10::Some(0x0102).hash_tree_root_40(),
        Ok(h(&word(0x0102), &word(1)))
    );
    assert_eq!(X10::Some(0x0102).to_ssz(), vec![1, 2, 1]);
}

#[test]
fn x11_progressive_list_of_uint128() {
    let list: ShakeProgressiveList<u128> = Shake(vec![1u128, 2, 3, 4, 5].into());
    let pair = |a: u128, b: u128| {
        let mut node = ZERO_NODE_40;
        node[..16].copy_from_slice(&a.to_le_bytes());
        node[16..32].copy_from_slice(&b.to_le_bytes());
        node
    };
    let (u0, u1, u2) = (pair(1, 2), pair(3, 4), word(5));
    let right = h(&h(&h(&u1, &u2), &z1()), &ZERO_NODE_40);
    assert_eq!(list.hash_tree_root_40(), Ok(h(&h(&u0, &right), &word(5))));
}

#[test]
fn x12_x13_byte_vectors() {
    let b40: [u8; 40] = core::array::from_fn(|i| i as u8);
    assert_eq!(Shake(b40).hash_tree_root_40(), Ok(b40));
    let root: ShakeRoot = Shake(b40);
    assert_eq!(root.hash_tree_root_40(), Ok(b40));
    let b41: [u8; 41] = core::array::from_fn(|i| i as u8);
    let bytes: ShakeBytes<41> = Shake(b41);
    assert_eq!(
        bytes.hash_tree_root_40(),
        Ok(h(&chunk(&b41[..40]), &chunk(&b41[40..])))
    );
}

#[test]
fn x14_empty_list_of_uint128() {
    let list: ShakeList<u128, 5> = Shake(SszList::new());
    assert_eq!(list.hash_tree_root_40(), Ok(h(&h(&z1(), &z1()), &word(0))));
}

#[test]
fn vector_d_list_of_byte_vectors() {
    let item: [u8; 80] = core::array::from_fn(|i| i as u8);
    let list: ShakeList<ShakeBytes<80>, 4> = Shake(SszList::try_from(vec![Shake(item)]).unwrap());
    let element = h(
        item[..40].try_into().unwrap(),
        item[40..].try_into().unwrap(),
    );
    let expected = h(&h(&h(&element, &ZERO_NODE_40), &z1()), &word(1));
    assert_eq!(list.hash_tree_root_40(), Ok(expected));
}

#[test]
fn shake_keeps_the_serialization() {
    let inner: SszList<u64, 9> = SszList::try_from(vec![1u64, 2, 3]).unwrap();
    let list: ShakeList<u64, 9> = Shake(inner.clone());
    assert_eq!(list.to_ssz(), inner.to_ssz());
    assert_eq!(list.encoded_len(), inner.encoded_len());
    assert_eq!(
        ShakeList::<u64, 9>::from_ssz_bytes(&inner.to_ssz()),
        Ok(list)
    );
    let bytes: ShakeBytes<48> = Shake([7u8; 48]);
    assert_eq!(bytes.to_ssz(), vec![7u8; 48]);
    assert_eq!(<ShakeBytes<48> as SszEncode>::fixed_size(), 48);
    assert!(<ShakeBytes<48> as SszDecode>::is_fixed_size());
    assert!(ShakeList::<u64, 2>::from_ssz_bytes(&inner.to_ssz()).is_err());
}

/// A container with `Shake` fields encodes as the same container of the inner types.
#[derive(HashTreeRoot40, SszEncode, SszDecode, Debug, PartialEq)]
#[ssz(hash = "shake256_320")]
struct Block {
    slot: u64,
    parent: ShakeRoot,
    items: ShakeList<u32, 16>,
}

#[derive(SszEncode)]
struct PlainBlock {
    slot: u64,
    parent: [u8; 40],
    items: SszList<u32, 16>,
}

#[test]
fn derived_container() {
    let block = Block {
        slot: 3,
        parent: Shake([9u8; 40]),
        items: Shake(SszList::try_from(vec![5u32, 6]).unwrap()),
    };
    let plain = PlainBlock {
        slot: 3,
        parent: [9u8; 40],
        items: SszList::try_from(vec![5u32, 6]).unwrap(),
    };
    assert_eq!(block.to_ssz(), plain.to_ssz());
    assert_eq!(Block::from_ssz_bytes(&plain.to_ssz()).as_ref(), Ok(&block));
    let items = {
        let mut c = ZERO_NODE_40;
        c[..4].copy_from_slice(&5u32.to_le_bytes());
        c[4..8].copy_from_slice(&6u32.to_le_bytes());
        // 16 `uint32` are two chunks.
        h(&h(&c, &ZERO_NODE_40), &word(2))
    };
    let expected = h(&h(&word(3), &[9u8; 40]), &h(&items, &ZERO_NODE_40));
    assert_eq!(block.hash_tree_root_40(), Ok(expected));
}

#[test]
fn errors_propagate_from_fields() {
    // A selector outside `1..=127` cannot be written: the derive refuses it at compile time.
    // A list over its limit cannot be built either; the only runtime errors are allocation
    // failures, so a valid value always has a root.
    let list: ShakeList<Block, 2> = Shake(SszList::new());
    assert!(list.hash_tree_root_40().is_ok());
}

#[test]
fn zero_length_vectors_are_illegal() {
    let bytes: ShakeBytes<0> = Shake([]);
    assert_eq!(
        bytes.hash_tree_root_40(),
        Err(Merkle40Error::InvalidDeclaration)
    );
    let vector: ShakeVector<u64, 0> = Shake(SszVector::try_from(vec![]).unwrap());
    assert_eq!(
        vector.hash_tree_root_40(),
        Err(Merkle40Error::InvalidDeclaration)
    );
    let bits: ShakeBitvector<0> = Shake(SszBitvector::new());
    assert_eq!(
        bits.hash_tree_root_40(),
        Err(Merkle40Error::InvalidDeclaration)
    );
    // Empty lists and bitlists are legal values, and an empty tree is the zero chunk.
    let list: ShakeList<u64, 4> = Shake(SszList::new());
    assert!(list.hash_tree_root_40().is_ok());
    let list: ShakeList<u64, 0> = Shake(SszList::new());
    assert_eq!(list.hash_tree_root_40(), Ok(h(&ZERO_NODE_40, &word(0))));
    let bitlist: ShakeBitlist<8> = Shake(SszBitlist::new());
    assert!(bitlist.hash_tree_root_40().is_ok());
    let progressive: ShakeProgressiveList<u64> = Shake(Vec::new().into());
    assert_eq!(
        progressive.hash_tree_root_40(),
        Ok(h(&ZERO_NODE_40, &word(0)))
    );
    let progressive: ShakeProgressiveBitlist = Shake(ProgressiveBitlist::new());
    assert!(progressive.hash_tree_root_40().is_ok());
    assert_eq!(merkleize_40(&[], None), Ok(ZERO_NODE_40));
}

/// A fixed-size element whose vectors of two overflow `usize`.
#[derive(Debug)]
struct Huge;

impl SszEncode for Huge {
    fn is_fixed_size() -> bool {
        true
    }

    fn fixed_size() -> usize {
        usize::MAX / 2 + 1
    }

    fn encoded_len(&self) -> usize {
        <Self as SszEncode>::fixed_size()
    }

    fn ssz_append(&self, _buf: &mut Vec<u8>) {
        unreachable!("never encoded")
    }
}

impl SszDecode for Huge {
    fn is_fixed_size() -> bool {
        true
    }

    fn fixed_size() -> usize {
        usize::MAX / 2 + 1
    }

    fn from_ssz_bytes(_bytes: &[u8]) -> Result<Self, libssz::DecodeError> {
        unreachable!("never decoded")
    }
}

impl HashTreeRoot40 for Huge {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        Ok(ZERO_NODE_40)
    }
}

impl Element40 for Huge {
    type Strategy = Composite;
}

#[test]
fn shake_vector_sizes_do_not_wrap_around() {
    assert_eq!(<ShakeVector<u64, 3> as SszEncode>::fixed_size(), 24);
    assert_eq!(<ShakeVector<u64, 3> as SszDecode>::fixed_size(), 24);
    assert_eq!(
        <ShakeVector<ShakeList<u8, 4>, 3> as SszEncode>::fixed_size(),
        0
    );
    assert_eq!(
        <ShakeVector<Huge, 1> as SszEncode>::fixed_size(),
        usize::MAX / 2 + 1
    );
}

#[test]
#[should_panic(expected = "overflows usize")]
fn shake_vector_encoded_size_overflow_panics() {
    <ShakeVector<Huge, 2> as SszEncode>::fixed_size();
}

#[test]
#[should_panic(expected = "overflows usize")]
fn shake_vector_decoded_size_overflow_panics() {
    <ShakeVector<Huge, 2> as SszDecode>::fixed_size();
}

/// A variable-size element, whose fixed size must never be asked for.
#[derive(Debug, PartialEq)]
struct Var(Vec<u8>);

impl SszEncode for Var {
    fn is_fixed_size() -> bool {
        false
    }

    fn fixed_size() -> usize {
        panic!("the fixed size of a variable-size type was asked for")
    }

    fn encoded_len(&self) -> usize {
        self.0.len()
    }

    fn ssz_append(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.0);
    }
}

impl SszDecode for Var {
    fn is_fixed_size() -> bool {
        false
    }

    fn fixed_size() -> usize {
        panic!("the fixed size of a variable-size type was asked for")
    }

    fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, libssz::DecodeError> {
        Ok(Var(bytes.to_vec()))
    }
}

impl HashTreeRoot40 for Var {
    fn hash_tree_root_40(&self) -> Result<Node40, Merkle40Error> {
        Ok(ZERO_NODE_40)
    }
}

impl Element40 for Var {
    type Strategy = Composite;
}

#[test]
fn shake_vectors_of_variable_size_elements_skip_their_fixed_size() {
    assert!(!<ShakeVector<Var, 2> as SszEncode>::is_fixed_size());
    assert!(!<ShakeVector<Var, 2> as SszDecode>::is_fixed_size());
    assert_eq!(<ShakeVector<Var, 2> as SszEncode>::fixed_size(), 0);
    assert_eq!(<ShakeVector<Var, 2> as SszDecode>::fixed_size(), 0);
    let vector: ShakeVector<Var, 2> =
        Shake(SszVector::try_from(vec![Var(vec![1, 2]), Var(vec![3])]).unwrap());
    // Two offsets, then the two bodies.
    let bytes = vector.to_ssz();
    assert_eq!(bytes, vec![8, 0, 0, 0, 10, 0, 0, 0, 1, 2, 3]);
    assert_eq!(vector.encoded_len(), bytes.len());
    assert_eq!(ShakeVector::<Var, 2>::from_ssz_bytes(&bytes), Ok(vector));
}

/// The twins of the types of `shadowed`, derived where `None`, `Some`, `Ok` and `Err` are the
/// prelude's.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320")]
struct PlainOne {
    a: u64,
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320")]
struct PlainThree {
    a: u64,
    b: u64,
    c: ShakeList<u8, 4>,
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum PlainChoice {
    #[ssz(selector = 1)]
    P(X08),
    #[ssz(selector = 2)]
    Q(X08),
}

/// The same types as their twins, derived next to a `None`, a `Some`, an `Ok` and an `Err` of
/// the caller's own, which the expansion must not pick up.
#[allow(non_upper_case_globals, non_snake_case, dead_code)]
mod shadowed {
    use libssz_types::eip8526::{HashTreeRoot40, ShakeList};

    const None: core::option::Option<usize> = core::option::Option::Some(2);

    fn Some<T>(_value: T) -> core::option::Option<T> {
        core::option::Option::None
    }

    fn Ok<T, E>(_value: T) -> core::result::Result<T, E> {
        panic!("the caller's Ok")
    }

    fn Err<T, E>(_error: E) -> core::result::Result<T, E> {
        panic!("the caller's Err")
    }

    #[derive(HashTreeRoot40)]
    #[ssz(hash = "shake256_320")]
    pub struct One {
        pub a: u64,
    }

    #[derive(HashTreeRoot40)]
    #[ssz(hash = "shake256_320")]
    pub struct Three {
        pub a: u64,
        pub b: u64,
        pub c: ShakeList<u8, 4>,
    }

    #[derive(HashTreeRoot40)]
    #[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0, 1])]
    pub struct Progressive {
        pub a: u64,
        pub b: u64,
    }

    #[derive(HashTreeRoot40)]
    #[ssz(hash = "shake256_320", enum_behaviour = "union")]
    pub enum Maybe {
        None,
        Some(u16),
    }

    #[derive(HashTreeRoot40)]
    #[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
    pub enum Choice {
        #[ssz(selector = 1)]
        P(Progressive),
        #[ssz(selector = 2)]
        Q(Progressive),
    }
}

#[test]
fn derived_roots_ignore_shadowed_prelude_names() {
    use shadowed::*;
    assert_eq!(
        One { a: 5 }.hash_tree_root_40(),
        PlainOne { a: 5 }.hash_tree_root_40()
    );
    assert_eq!(One { a: 5 }.hash_tree_root_40(), Ok(word(5)));
    let c = Shake(SszList::try_from(vec![1u8, 2]).unwrap());
    let plain = PlainThree {
        a: 1,
        b: 2,
        c: c.clone(),
    };
    assert!(plain.hash_tree_root_40().is_ok());
    assert_eq!(
        Three { a: 1, b: 2, c }.hash_tree_root_40(),
        plain.hash_tree_root_40()
    );
    assert_eq!(
        Progressive { a: 7, b: 9 }.hash_tree_root_40(),
        X08 { a: 7, b: 9 }.hash_tree_root_40()
    );
    assert_eq!(
        Maybe::None.hash_tree_root_40(),
        X10::None.hash_tree_root_40()
    );
    assert_eq!(
        Maybe::Some(3).hash_tree_root_40(),
        X10::Some(3).hash_tree_root_40()
    );
    assert_eq!(
        Choice::P(Progressive { a: 7, b: 9 }).hash_tree_root_40(),
        PlainChoice::P(X08 { a: 7, b: 9 }).hash_tree_root_40()
    );
    assert_eq!(
        Choice::Q(Progressive { a: 7, b: 9 }).hash_tree_root_40(),
        PlainChoice::Q(X08 { a: 7, b: 9 }).hash_tree_root_40()
    );
    assert_eq!(
        <Choice as libssz_merkle::merkle8526::SszSchema40>::SCHEMA_40,
        PlainChoice::SCHEMA_40
    );
    assert_eq!(
        <Maybe as libssz_merkle::merkle8526::SszSchema40>::SCHEMA_40,
        X10::SCHEMA_40
    );
}

fn claim(index: u64, selector: u8, allow_zero: bool) -> SelectorClaim40 {
    SelectorClaim40 {
        index,
        selector,
        allow_zero,
    }
}

#[test]
fn union_proofs_check_the_selector() {
    use PathStep40::*;
    let schema = X10::SCHEMA_40;
    let root = X10::Some(0x0102).hash_tree_root_40().unwrap();
    let leaf = word(0x0102);
    let proof = [word(1)];
    assert_eq!(
        resolve_path_40(&schema, &[Index(1)]).map(|r| (r.index, r.selectors)),
        Ok((2, vec![claim(3, 1, true)]))
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(1)], &leaf, &proof, &root),
        Ok(true)
    );
    // The branch alone is just as valid for the `None` option, at the same index: only the
    // selector tells them apart.
    assert_eq!(verify_merkle_proof_40(&leaf, &proof, 2, &root), Ok(true));
    assert_eq!(
        verify_path_40(&schema, &[Index(0)], &leaf, &proof, &root),
        Ok(false)
    );
    // Selector 0, the `None` option, whose root is the zero chunk.
    let none = X10::None.hash_tree_root_40().unwrap();
    assert_eq!(
        verify_path_40(&schema, &[Index(0)], &ZERO_NODE_40, &[word(0)], &none),
        Ok(true)
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(1)], &ZERO_NODE_40, &[word(0)], &none),
        Ok(false)
    );
    assert_eq!(
        verify_path_40(&schema, &[Selector], &word(1), &[leaf], &root),
        Ok(true)
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(2)], &leaf, &proof, &root),
        Err(Merkle40Error::InvalidPath)
    );
}

/// The proof of `b` in `X09Union::Two(X09Two { a: 7, b: 9 })`: index 72, from the bottom.
fn x09_two_b_proof() -> Vec<Node40> {
    vec![
        ZERO_NODE_40,
        z1(),
        ZERO_NODE_40,
        word(7),
        word(0b11),
        word(2),
    ]
}

#[test]
fn compatible_union_proofs_check_the_selector() {
    use PathStep40::*;
    let schema = X09Union::SCHEMA_40;
    let value = X09Union::Two(X09Two { a: 7, b: 9 });
    let root = value.hash_tree_root_40().unwrap();
    let resolved = resolve_path_40(&schema, &[Index(2), Field("b")]).unwrap();
    assert_eq!(resolved.index, 72);
    assert_eq!(resolved.selectors, vec![claim(3, 2, false)]);
    let proof = x09_two_b_proof();
    assert_eq!(
        verify_path_40(&schema, &[Index(2), Field("b")], &word(9), &proof, &root),
        Ok(true)
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(1), Field("b")], &word(9), &proof, &root),
        Err(Merkle40Error::InvalidPath)
    );
    // `a` has the same index in both options (EIP-8016): a valid proof of it in option 2 is no
    // proof of it in option 1.
    let inner = h(&h(&h(&word(9), &ZERO_NODE_40), &z1()), &ZERO_NODE_40);
    let proof = [inner, word(0b11), word(2)];
    let in_two = resolve_path_40(&schema, &[Index(2), Field("a")]).unwrap();
    let in_one = resolve_path_40(&schema, &[Index(1), Field("a")]).unwrap();
    assert_eq!(in_two.index, 8);
    assert_eq!(in_one.index, 8);
    assert_eq!(verify_merkle_proof_40(&word(7), &proof, 8, &root), Ok(true));
    assert_eq!(
        verify_path_40(&schema, &[Index(2), Field("a")], &word(7), &proof, &root),
        Ok(true)
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(1), Field("a")], &word(7), &proof, &root),
        Ok(false)
    );
    // The active fields and the selector themselves.
    let progressive = h(&word(7), &inner);
    assert_eq!(
        verify_path_40(
            &schema,
            &[Index(2), ActiveFields],
            &word(0b11),
            &[progressive, word(2)],
            &root
        ),
        Ok(true)
    );
    let option = h(&progressive, &word(0b11));
    assert_eq!(
        verify_path_40(&schema, &[Selector], &word(2), &[option], &root),
        Ok(true)
    );
}

/// A compatible union of compatible unions.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum Nested {
    #[ssz(selector = 3)]
    Inner(X09Union),
}

/// A union of unions.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum Outer {
    None,
    Inner(X10),
}

#[test]
fn nested_union_proofs_check_every_selector() {
    use PathStep40::*;
    let schema = Nested::SCHEMA_40;
    let root = Nested::Inner(X09Union::Two(X09Two { a: 7, b: 9 }))
        .hash_tree_root_40()
        .unwrap();
    let path = [Index(3), Index(2), Field("b")];
    let resolved = resolve_path_40(&schema, &path).unwrap();
    assert_eq!(resolved.index, 136);
    assert_eq!(
        resolved.selectors,
        vec![claim(3, 3, false), claim(5, 2, false)]
    );
    let mut proof = x09_two_b_proof();
    proof.push(word(3));
    assert_eq!(
        verify_path_40(&schema, &path, &word(9), &proof, &root),
        Ok(true)
    );
    for forged in [0usize, 1] {
        let mut claims = resolved.selectors.clone();
        claims[forged].selector = 1;
        assert_eq!(
            verify_merkle_proof_with_selectors_40(&word(9), &proof, 136, &root, &claims),
            Ok(false)
        );
    }

    let schema = Outer::SCHEMA_40;
    assert_eq!(
        Outer::None.hash_tree_root_40(),
        Ok(h(&ZERO_NODE_40, &word(0)))
    );
    let root = Outer::Inner(X10::Some(5)).hash_tree_root_40().unwrap();
    assert_eq!(root, h(&h(&word(5), &word(1)), &word(1)));
    let resolved = resolve_path_40(&schema, &[Index(1), Index(1)]).unwrap();
    assert_eq!(resolved.index, 4);
    assert_eq!(
        resolved.selectors,
        vec![claim(3, 1, true), claim(5, 1, true)]
    );
    let proof = [word(1), word(1)];
    assert_eq!(
        verify_path_40(&schema, &[Index(1), Index(1)], &word(5), &proof, &root),
        Ok(true)
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(1), Index(0)], &word(5), &proof, &root),
        Ok(false)
    );
    assert_eq!(
        verify_path_40(&schema, &[Index(0), Index(1)], &word(5), &proof, &root),
        Err(Merkle40Error::InvalidPath)
    );
}

/// A container inside a union option.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum Wrapped {
    None,
    Block(Block),
}

#[test]
fn proofs_of_descendants_inside_an_option() {
    use PathStep40::*;
    let block = Block {
        slot: 3,
        parent: Shake([9u8; 40]),
        items: Shake(SszList::try_from(vec![5u32, 6]).unwrap()),
    };
    let block_root = block.hash_tree_root_40().unwrap();
    let schema = Wrapped::SCHEMA_40;
    assert_eq!(
        Wrapped::None.hash_tree_root_40(),
        Ok(h(&ZERO_NODE_40, &word(0)))
    );
    let root = Wrapped::Block(block).hash_tree_root_40().unwrap();
    assert_eq!(root, h(&block_root, &word(1)));
    let mut items = ZERO_NODE_40;
    items[..4].copy_from_slice(&5u32.to_le_bytes());
    items[4..8].copy_from_slice(&6u32.to_le_bytes());
    let slot_and_parent = h(&word(3), &[9u8; 40]);
    // `items[1]` is in the first of the two chunks of the list.
    let path = [Index(1), Field("items"), Index(1)];
    assert_eq!(resolve_path_40(&schema, &path).map(|r| r.index), Ok(40));
    let proof = [
        ZERO_NODE_40,
        word(2),
        ZERO_NODE_40,
        slot_and_parent,
        word(1),
    ];
    assert_eq!(
        verify_path_40(&schema, &path, &items, &proof, &root),
        Ok(true)
    );
    // Its length.
    let path = [Index(1), Field("items"), Length];
    assert_eq!(resolve_path_40(&schema, &path).map(|r| r.index), Ok(21));
    let proof = [
        h(&items, &ZERO_NODE_40),
        ZERO_NODE_40,
        slot_and_parent,
        word(1),
    ];
    assert_eq!(
        verify_path_40(&schema, &path, &word(2), &proof, &root),
        Ok(true)
    );
    assert_eq!(
        verify_path_40(
            &schema,
            &[Index(0), Field("items")],
            &word(2),
            &proof,
            &root
        ),
        Err(Merkle40Error::InvalidPath)
    );
}

#[test]
fn multiproofs_check_selector_claims() {
    use PathStep40::*;
    let schema = X09Union::SCHEMA_40;
    let root = X09Union::Two(X09Two { a: 7, b: 9 })
        .hash_tree_root_40()
        .unwrap();
    let a = resolve_path_40(&schema, &[Index(2), Field("a")]).unwrap();
    let b = resolve_path_40(&schema, &[Index(2), Field("b")]).unwrap();
    let indices = [a.index, b.index];
    assert_eq!(get_helper_indices(&indices), Ok(vec![73, 37, 19, 5, 3]));
    let helpers = [ZERO_NODE_40, z1(), ZERO_NODE_40, word(0b11), word(2)];
    let leaves = [word(7), word(9)];
    assert_eq!(a.selectors, b.selectors);
    assert_eq!(
        verify_merkle_multiproof_with_selectors_40(
            &leaves,
            &helpers,
            &indices,
            &root,
            &a.selectors
        ),
        Ok(true)
    );
    let forged = [claim(3, 1, false)];
    assert_eq!(
        verify_merkle_multiproof_with_selectors_40(&leaves, &helpers, &indices, &root, &forged),
        Ok(false)
    );
    let elsewhere = [claim(6, 2, false)];
    assert_eq!(
        verify_merkle_multiproof_with_selectors_40(&leaves, &helpers, &indices, &root, &elsewhere),
        Err(Merkle40Error::IncompleteProof)
    );
}
