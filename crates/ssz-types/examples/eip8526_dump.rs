//! Writes EIP-8526 SHAKE256/320 cases, each with libssz's answer, as JSON lines, for
//! `scripts/eip8526_crosscheck.py` to check against EthLib's Python bindings.
//!
//! ```text
//! cargo run --release -p libssz-types --features eip8526 --example eip8526_dump > dump.jsonl
//! ```
//!
//! The cases: the test vectors of the EIP, then pseudo-random values of every basic type in
//! vectors, lists and progressive lists, byte vectors and lists, bitfields, containers,
//! progressive containers and unions, and Merkle proofs and multiproofs, valid and tampered.

use libssz_merkle::merkle8526::{
    chunk_count_bits_40, chunk_count_bytes_40, compute_merkle_multiproof_40,
    compute_merkle_proof_40, length_word_40, list_root_40, merkleize_40, merkleize_bits_40,
    merkleize_bits_progressive_40, merkleize_bytes_40, mix_in_length_40, pack_basic_40,
    progressive_list_root_40, vector_root_40, verify_merkle_multiproof_40, verify_merkle_proof_40,
    Basic40, Element40, Merkle40Error, Node40, Uint256,
};
use libssz_types::eip8526::{
    HashTreeRoot40, Shake, ShakeBitlist, ShakeBitvector, ShakeBytes, ShakeList,
    ShakeProgressiveList,
};
use libssz_types::{SszBitlist, SszBitvector, SszList};

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next() as u8).collect()
    }

    fn node(&mut self) -> Node40 {
        self.bytes(40).try_into().unwrap()
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn quoted(s: &str) -> String {
    format!("\"{s}\"")
}

fn hex_list(nodes: &[Node40]) -> String {
    let items: Vec<String> = nodes.iter().map(|n| quoted(&hex(n))).collect();
    format!("[{}]", items.join(","))
}

/// libssz's answer: a root in hex, or `"error"`.
fn answer(result: Result<Node40, Merkle40Error>) -> String {
    match result {
        Ok(root) => quoted(&hex(&root)),
        Err(_) => quoted("error"),
    }
}

fn answer_bool(result: Result<bool, Merkle40Error>) -> String {
    match result {
        Ok(b) => b.to_string(),
        Err(_) => quoted("error"),
    }
}

fn answer_nodes(result: Result<Vec<Node40>, Merkle40Error>) -> String {
    match result {
        Ok(nodes) => hex_list(&nodes),
        Err(_) => quoted("error"),
    }
}

/// A basic type of the dump: its EthLib descriptor and the JSON of a value.
trait Kind: Basic40 + Element40 {
    fn ty() -> String;
    fn json(&self) -> String;
    fn random(rng: &mut Rng) -> Self;
}

macro_rules! uint_kind {
    ($t:ty, $w:expr) => {
        impl Kind for $t {
            fn ty() -> String {
                format!("{{\"uint\":{}}}", $w)
            }
            fn json(&self) -> String {
                format!("{{\"uint_le\":\"{}\"}}", hex(&self.to_le_bytes()))
            }
            fn random(rng: &mut Rng) -> Self {
                // Small values and full-width ones, so that the zero bytes of a chunk show.
                if rng.below(4) == 0 {
                    rng.below(3) as $t
                } else {
                    let mut b = [0u8; $w];
                    for x in b.iter_mut() {
                        *x = rng.next() as u8;
                    }
                    <$t>::from_le_bytes(b)
                }
            }
        }
    };
}

uint_kind!(u8, 1);
uint_kind!(u16, 2);
uint_kind!(u32, 4);
uint_kind!(u64, 8);
uint_kind!(u128, 16);

impl Kind for bool {
    fn ty() -> String {
        quoted("bool")
    }
    fn json(&self) -> String {
        format!("{{\"bool\":{self}}}")
    }
    fn random(rng: &mut Rng) -> Self {
        rng.below(2) == 1
    }
}

impl Kind for Uint256 {
    fn ty() -> String {
        "{\"uint\":32}".into()
    }
    fn json(&self) -> String {
        format!("{{\"uint_le\":\"{}\"}}", hex(&self.0))
    }
    fn random(rng: &mut Rng) -> Self {
        Uint256(rng.bytes(32).try_into().unwrap())
    }
}

fn seq<T: Kind>(values: &[T]) -> String {
    let items: Vec<String> = values.iter().map(Kind::json).collect();
    format!("{{\"seq\":[{}]}}", items.join(","))
}

fn bits_json(bits: &[bool]) -> String {
    let items: Vec<String> = bits.iter().map(|b| b.to_string()).collect();
    format!("{{\"bits\":[{}]}}", items.join(","))
}

/// The bitvector of `bits`, which has `N` of them.
fn bitvector<const N: usize>(bits: &[bool]) -> SszBitvector<N> {
    assert_eq!(bits.len(), N);
    let mut vector = SszBitvector::new();
    for (i, &bit) in bits.iter().enumerate() {
        vector.set(i, bit).unwrap();
    }
    vector
}

/// The packed bytes of `bits`.
fn pack(bits: &[bool]) -> Vec<u8> {
    let mut bytes = vec![0u8; bits.len().div_ceil(8)];
    for (i, &b) in bits.iter().enumerate() {
        if b {
            bytes[i / 8] |= 1 << (i % 8);
        }
    }
    bytes
}

struct Dump {
    lines: Vec<String>,
}

impl Dump {
    fn root(&mut self, name: &str, ty: &str, value: &str, rust: Result<Node40, Merkle40Error>) {
        self.lines.push(format!(
            "{{\"kind\":\"root\",\"name\":\"{name}\",\"type\":{ty},\"value\":{value},\"rust\":{}}}",
            answer(rust)
        ));
    }

    fn tagged_root(
        &mut self,
        name: &str,
        ty: &str,
        value: &str,
        rust: Result<Node40, Merkle40Error>,
    ) {
        self.lines.push(format!(
            "{{\"kind\":\"tagged_root\",\"name\":\"{name}\",\"type\":{ty},\"value\":{value},\"rust\":{}}}",
            answer(rust)
        ));
    }

    fn proof(&mut self, name: &str, leaf: &Node40, branch: &[Node40], index: u64, root: &Node40) {
        self.lines.push(format!(
            "{{\"kind\":\"proof\",\"name\":\"{name}\",\"leaf\":\"{}\",\"branch\":{},\"index\":{index},\"root\":\"{}\",\"rust\":{}}}",
            hex(leaf),
            hex_list(branch),
            hex(root),
            answer_bool(verify_merkle_proof_40(leaf, branch, index, root))
        ));
    }

    fn multiproof(
        &mut self,
        name: &str,
        leaves: &[Node40],
        proof: &[Node40],
        indices: &[u64],
        root: &Node40,
    ) {
        let idx: Vec<String> = indices.iter().map(u64::to_string).collect();
        self.lines.push(format!(
            "{{\"kind\":\"multiproof\",\"name\":\"{name}\",\"leaves\":{},\"proof\":{},\"indices\":[{}],\"root\":\"{}\",\"rust\":{}}}",
            hex_list(leaves),
            hex_list(proof),
            idx.join(","),
            hex(root),
            answer_bool(verify_merkle_multiproof_40(leaves, proof, indices, root))
        ));
    }
}

/// Vectors, lists and progressive lists of `T`, of many lengths.
fn sequences<T: Kind>(dump: &mut Dump, rng: &mut Rng) {
    let mut lengths: Vec<usize> = (0..=48).collect();
    lengths.extend([63, 64, 65, 100, 127, 128, 129, 200, 321]);
    for len in lengths {
        let values: Vec<T> = (0..len).map(|_| T::random(rng)).collect();
        let value = seq(&values);
        if len > 0 {
            let ty = format!("{{\"vector\":[{},{len}]}}", T::ty());
            dump.root("vector", &ty, &value, vector_root_40(&values));
        }
        for limit in [len, len + 1, 2 * len + 7, 1000, len.saturating_sub(1)] {
            let ty = format!("{{\"list\":[{},{limit}]}}", T::ty());
            dump.root("list", &ty, &value, list_root_40(&values, limit));
        }
        let ty = format!("{{\"progressive_list\":[{},null]}}", T::ty());
        dump.root(
            "progressive_list",
            &ty,
            &value,
            progressive_list_root_40(&values),
        );
    }
}

/// Byte vectors, byte lists and bitfields of many lengths.
fn bytes_and_bits(dump: &mut Dump, rng: &mut Rng) {
    for len in (0..=130).chain([199, 200, 201, 400, 1000]) {
        let data = rng.bytes(len);
        let value = format!("{{\"bytes\":\"{}\"}}", hex(&data));
        if len > 0 {
            let ty = format!("{{\"byte_vector\":{len}}}");
            dump.root(
                "byte_vector",
                &ty,
                &value,
                merkleize_bytes_40(&data, Some(chunk_count_bytes_40(len))),
            );
        }
        for limit in [len, len + 39, 4096] {
            let ty = format!("{{\"byte_list\":{limit}}}");
            let rust = merkleize_bytes_40(&data, Some(chunk_count_bytes_40(limit)))
                .map(|root| mix_in_length_40(&root, len));
            dump.root("byte_list", &ty, &value, rust);
        }
    }
    for n in (0..=40).chain([319, 320, 321, 577, 639, 640, 641, 1000, 2048]) {
        let bits: Vec<bool> = (0..n).map(|_| rng.below(3) == 0).collect();
        let bytes = pack(&bits);
        let value = bits_json(&bits);
        if n > 0 {
            let ty = format!("{{\"bitvector\":{n}}}");
            dump.root(
                "bitvector",
                &ty,
                &value,
                merkleize_bits_40(&bytes, n, Some(chunk_count_bits_40(n))),
            );
        }
        for limit in [n, n + 1, 641, 4096] {
            let ty = format!("{{\"bitlist\":{limit}}}");
            let rust = if n > limit {
                Err(Merkle40Error::LengthExceedsLimit)
            } else {
                merkleize_bits_40(&bytes, n, Some(chunk_count_bits_40(limit)))
                    .map(|root| mix_in_length_40(&root, n))
            };
            dump.root("bitlist", &ty, &value, rust);
        }
        let rust = merkleize_bits_progressive_40(&bytes, n).map(|root| mix_in_length_40(&root, n));
        dump.root(
            "progressive_bitlist",
            "{\"progressive_bitlist\":null}",
            &value,
            rust,
        );
    }
}

/// A container of most kinds of field.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320")]
struct Mixed {
    a: u64,
    b: bool,
    c: ShakeBytes<32>,
    d: ShakeList<u16, 50>,
    e: ShakeBitvector<10>,
    f: ShakeBitlist<700>,
    g: ShakeProgressiveList<u32>,
    h: Uint256,
}

const MIXED_TYPE: &str = "{\"container\":[[\"a\",{\"uint\":8}],[\"b\",\"bool\"],[\"c\",{\"byte_vector\":32}],[\"d\",{\"list\":[{\"uint\":2},50]}],[\"e\",{\"bitvector\":10}],[\"f\",{\"bitlist\":700}],[\"g\",{\"progressive_list\":[{\"uint\":4},null]}],[\"h\",{\"uint\":32}]]}";

/// A progressive container with gaps.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0, 1, 1, 0, 0, 1])]
struct Gaps {
    a: u8,
    b: ShakeList<u64, 9>,
    c: Mixed,
    d: u128,
}

/// The two options of [`Choice`], compatible as EIP-8016 asks: `x` at position 0 in both.
#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1])]
struct Small {
    x: u64,
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", progressive_container, active_fields = [1, 0, 1])]
struct Large {
    x: u64,
    y: ShakeBytes<20>,
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "compatible_union")]
enum Choice {
    #[ssz(selector = 5)]
    Small(Small),
    #[ssz(selector = 127)]
    Large(Large),
}

#[derive(HashTreeRoot40)]
#[ssz(hash = "shake256_320", enum_behaviour = "union")]
enum Maybe {
    None,
    Some(u16),
    Bytes(ShakeBytes<20>),
}

fn mixed(rng: &mut Rng) -> (Mixed, String) {
    let a = u64::random(rng);
    let b = bool::random(rng);
    let c: [u8; 32] = rng.bytes(32).try_into().unwrap();
    let d: Vec<u16> = (0..rng.below(51)).map(|_| u16::random(rng)).collect();
    let e: Vec<bool> = (0..10).map(|_| bool::random(rng)).collect();
    let f: Vec<bool> = (0..rng.below(701)).map(|_| bool::random(rng)).collect();
    let g: Vec<u32> = (0..rng.below(30)).map(|_| u32::random(rng)).collect();
    let h = Uint256::random(rng);
    let json = format!(
        "{{\"seq\":[{},{},{{\"bytes\":\"{}\"}},{},{},{},{},{}]}}",
        a.json(),
        b.json(),
        hex(&c),
        seq(&d),
        bits_json(&e),
        bits_json(&f),
        seq(&g),
        h.json()
    );
    let value = Mixed {
        a,
        b,
        c: Shake(c),
        d: Shake(SszList::try_from(d).unwrap()),
        e: Shake(bitvector(&e)),
        f: Shake(SszBitlist::try_from(f).unwrap()),
        g: Shake(g.into()),
        h,
    };
    (value, json)
}

fn composites(dump: &mut Dump, rng: &mut Rng) {
    for _ in 0..40 {
        let (value, json) = mixed(rng);
        dump.root("container", MIXED_TYPE, &json, value.hash_tree_root_40());
    }
    let gaps_type = format!(
        "{{\"progressive_container\":[[true,false,true,true,false,false,true],[[\"a\",{{\"uint\":1}}],[\"b\",{{\"list\":[{{\"uint\":8}},9]}}],[\"c\",{MIXED_TYPE}],[\"d\",{{\"uint\":16}}]]]}}"
    );
    for _ in 0..20 {
        let a = u8::random(rng);
        let b: Vec<u64> = (0..rng.below(10)).map(|_| u64::random(rng)).collect();
        let (c, c_json) = mixed(rng);
        let d = u128::random(rng);
        let json = format!(
            "{{\"seq\":[{},{},{c_json},{}]}}",
            a.json(),
            seq(&b),
            d.json()
        );
        let value = Gaps {
            a,
            b: Shake(SszList::try_from(b).unwrap()),
            c,
            d,
        };
        dump.root(
            "progressive_container",
            &gaps_type,
            &json,
            value.hash_tree_root_40(),
        );
    }
    let choice_type = "{\"compatible_union\":[[5,{\"progressive_container\":[[true],[[\"x\",{\"uint\":8}]]]}],[127,{\"progressive_container\":[[true,false,true],[[\"x\",{\"uint\":8}],[\"y\",{\"byte_vector\":20}]]]}]]}";
    for _ in 0..20 {
        let x = u64::random(rng);
        let (value, json) = if rng.below(2) == 0 {
            (
                Choice::Small(Small { x }),
                format!("{{\"union\":[5,{{\"seq\":[{}]}}]}}", x.json()),
            )
        } else {
            let y: [u8; 20] = rng.bytes(20).try_into().unwrap();
            (
                Choice::Large(Large { x, y: Shake(y) }),
                format!(
                    "{{\"union\":[127,{{\"seq\":[{},{{\"bytes\":\"{}\"}}]}}]}}",
                    x.json(),
                    hex(&y)
                ),
            )
        };
        dump.root(
            "compatible_union",
            choice_type,
            &json,
            value.hash_tree_root_40(),
        );
    }
    let maybe_type = "{\"union\":{\"hash\":\"shake256_320\",\"body\":[null,{\"uint\":2},{\"byte_vector\":{\"hash\":\"shake256_320\",\"body\":20}}]}}";
    for _ in 0..20 {
        let (value, json) = match rng.below(3) {
            0 => (Maybe::None, "{\"union\":[0,{\"seq\":[]}]}".to_string()),
            1 => {
                let v = u16::random(rng);
                (Maybe::Some(v), format!("{{\"union\":[1,{}]}}", v.json()))
            }
            _ => {
                let y: [u8; 20] = rng.bytes(20).try_into().unwrap();
                (
                    Maybe::Bytes(Shake(y)),
                    format!("{{\"union\":[2,{{\"bytes\":\"{}\"}}]}}", hex(&y)),
                )
            }
        };
        dump.tagged_root("union", maybe_type, &json, value.hash_tree_root_40());
    }
    // A list of containers.
    for len in [0usize, 1, 2, 3, 5] {
        let items: Vec<(Mixed, String)> = (0..len).map(|_| mixed(rng)).collect();
        let json = format!(
            "{{\"seq\":[{}]}}",
            items
                .iter()
                .map(|(_, j)| j.clone())
                .collect::<Vec<_>>()
                .join(",")
        );
        let list: ShakeList<Mixed, 5> = Shake(
            SszList::try_from(items.into_iter().map(|(m, _)| m).collect::<Vec<_>>()).unwrap(),
        );
        let ty = format!("{{\"list\":[{MIXED_TYPE},5]}}");
        dump.root("list_of_containers", &ty, &json, list.hash_tree_root_40());
    }
}

fn chunk_trees(dump: &mut Dump, rng: &mut Rng) {
    for len in 0..=70usize {
        let chunks: Vec<Node40> = (0..len).map(|_| rng.node()).collect();
        for limit in [None, Some(len), Some(len + 3), Some(256)] {
            let limit_json = limit.map_or("null".to_string(), |l| l.to_string());
            dump.lines.push(format!(
                "{{\"kind\":\"chunks_root\",\"chunks\":{},\"limit\":{limit_json},\"rust\":{}}}",
                hex_list(&chunks),
                answer(merkleize_40(&chunks, limit))
            ));
            let Ok(root) = merkleize_40(&chunks, limit) else {
                continue;
            };
            let height = libssz_merkle::merkle8526::ceil_log2_40(limit.unwrap_or(len).max(len));
            // A few indices at every depth, with their branches, valid and tampered.
            for _ in 0..4 {
                let depth = rng.below(height as u64 + 1) as usize;
                let index = (1u64 << depth) + rng.below(1u64 << depth);
                let branch = compute_merkle_proof_40(&chunks, limit, index).unwrap();
                let leaf = node_of(&chunks, limit, index);
                dump.proof("valid", &leaf, &branch, index, &root);
                let mut bad = leaf;
                bad[rng.below(40) as usize] ^= 1;
                dump.proof("tampered_leaf", &bad, &branch, index, &root);
                if !branch.is_empty() {
                    let mut bad = branch.clone();
                    let i = rng.below(bad.len() as u64) as usize;
                    bad[i][0] ^= 0x80;
                    dump.proof("tampered_sibling", &leaf, &bad, index, &root);
                    dump.proof("short_branch", &leaf, &branch[1..], index, &root);
                }
                let mut long = branch.clone();
                long.push(rng.node());
                dump.proof("long_branch", &leaf, &long, index, &root);
                let mut bad_root = root;
                bad_root[39] ^= 1;
                dump.proof("tampered_root", &leaf, &branch, index, &bad_root);
            }
            dump.proof("index_0", &root, &[], 0, &root);
            dump.proof("depth_0", &root, &[], 1, &root);
            // Multiproofs of a few unrelated indices.
            if height >= 2 {
                let depth = height;
                let mut indices: Vec<u64> = Vec::new();
                for _ in 0..3 {
                    let index = (1u64 << depth) + rng.below(1u64 << depth);
                    if !indices.contains(&index) {
                        indices.push(index);
                    }
                }
                let proof = compute_merkle_multiproof_40(&chunks, limit, &indices).unwrap();
                let leaves: Vec<Node40> = indices
                    .iter()
                    .map(|&i| node_of(&chunks, limit, i))
                    .collect();
                dump.multiproof("valid", &leaves, &proof, &indices, &root);
                let mut bad = leaves.clone();
                bad[0][5] ^= 2;
                dump.multiproof("tampered_leaf", &bad, &proof, &indices, &root);
                if !proof.is_empty() {
                    dump.multiproof("short_proof", &leaves, &proof[1..], &indices, &root);
                }
                let mut dup = indices.clone();
                dup.push(indices[0]);
                let mut dup_leaves = leaves.clone();
                dup_leaves.push(leaves[0]);
                dump.multiproof("duplicate", &dup_leaves, &proof, &dup, &root);
                let mut related = indices.clone();
                related.push(indices[0] >> 1);
                let mut related_leaves = leaves.clone();
                related_leaves.push(leaves[0]);
                dump.multiproof("related", &related_leaves, &proof, &related, &root);
                dump.multiproof("leaf_count", &leaves[1..], &proof, &indices, &root);
            }
            dump.multiproof("root_alone", &[root], &[], &[1], &root);
            dump.multiproof("empty", &[], &[], &[], &root);
        }
    }
}

/// The node at `index` of the tree of `chunks` and `limit`: the root its branch rebuilds,
/// computed here from the bottom.
fn node_of(chunks: &[Node40], limit: Option<usize>, index: u64) -> Node40 {
    let height =
        libssz_merkle::merkle8526::ceil_log2_40(limit.unwrap_or(chunks.len()).max(chunks.len()));
    let depth = 63 - index.leading_zeros() as usize;
    let below = height - depth;
    let start = ((index - (1u64 << depth)) as usize) << below;
    let end = (start + (1usize << below)).min(chunks.len());
    let part = if start < chunks.len() {
        &chunks[start..end]
    } else {
        &[][..]
    };
    merkleize_40(part, Some(1usize << below)).unwrap()
}

/// Typed branches and multiproofs, built by EthLib from the value, against libssz's chunk trees.
fn typed_proofs(dump: &mut Dump, rng: &mut Rng) {
    for len in [1usize, 2, 5, 6, 7, 11, 20, 33] {
        let values: Vec<u64> = (0..len).map(|_| u64::random(rng)).collect();
        let chunks = pack_basic_40(&values).unwrap();
        let height = libssz_merkle::merkle8526::ceil_log2_40(chunks.len());
        // `Vector[uint64, len]`: the tree is that of the chunks.
        let ty = format!("{{\"vector\":[{{\"uint\":8}},{len}]}}");
        for index in 1..(1u64 << (height + 1)) {
            dump.lines.push(format!(
                "{{\"kind\":\"branch\",\"type\":{ty},\"value\":{},\"index\":{index},\"rust\":{}}}",
                seq(&values),
                answer_nodes(compute_merkle_proof_40(&chunks, None, index))
            ));
        }
        // `List[uint64, 40]`: the data tree is the node 2, the length the node 3.
        let limit = 40;
        let ty = format!("{{\"list\":[{{\"uint\":8}},{limit}]}}");
        let data_height = 3; // 40 values, 8 chunks.
        for index in 1..(1u64 << (data_height + 1)) {
            let depth = 63 - index.leading_zeros();
            let full = (1u64 << (depth + 1)) | (index - (1u64 << depth));
            let rust = compute_merkle_proof_40(&chunks, Some(8), index).map(|mut branch| {
                branch.push(length_word_40(len));
                branch
            });
            dump.lines.push(format!(
                "{{\"kind\":\"branch\",\"type\":{ty},\"value\":{},\"index\":{full},\"rust\":{}}}",
                seq(&values),
                answer_nodes(rust)
            ));
        }
        // Multiproofs of pairs of chunks of the vector.
        if chunks.len() >= 2 {
            let first = 1u64 << height;
            let indices = vec![first, first + chunks.len() as u64 - 1];
            let ty = format!("{{\"vector\":[{{\"uint\":8}},{len}]}}");
            dump.lines.push(format!(
                "{{\"kind\":\"helpers\",\"type\":{ty},\"value\":{},\"indices\":[{},{}],\"rust\":{}}}",
                seq(&values),
                indices[0],
                indices[1],
                answer_nodes(compute_merkle_multiproof_40(&chunks, None, &indices))
            ));
        }
    }
}

fn main() {
    let mut dump = Dump { lines: Vec::new() };
    let mut rng = Rng(8526);
    sequences::<bool>(&mut dump, &mut rng);
    sequences::<u8>(&mut dump, &mut rng);
    sequences::<u16>(&mut dump, &mut rng);
    sequences::<u32>(&mut dump, &mut rng);
    sequences::<u64>(&mut dump, &mut rng);
    sequences::<u128>(&mut dump, &mut rng);
    sequences::<Uint256>(&mut dump, &mut rng);
    bytes_and_bits(&mut dump, &mut rng);
    composites(&mut dump, &mut rng);
    chunk_trees(&mut dump, &mut rng);
    typed_proofs(&mut dump, &mut rng);
    for line in dump.lines {
        println!("{line}");
    }
}
