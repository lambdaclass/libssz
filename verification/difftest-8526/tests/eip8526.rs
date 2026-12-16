//! Differential tests of the EIP-8526 SHAKE256/320 code of `ssz-merkle` (libssz).
//!
//! The Lean proofs in `lean/Libssz/Eip8526/Proofs/` are about the Aeneas model of the reference
//! code (`keccak40.rs`, `merkle8526/`, `verif_example_8526.rs`), with hand-written models of
//! `Vec::try_reserve_exact` and `Schema40::validate`. These tests run the compiled Rust code, the
//! Aeneas model and EthLib's `EthLib.Serialization.Ssz.Eip8526` on the same inputs:
//!
//! * `model_and_spec_match_rust`: the test vectors of the EIP and of the examples, then
//!   generated inputs for every entry point of the proofs (the compression, the zero hashes, the
//!   trees, packing, mix-ins, proofs and generalized indices) and the roots of every example.
//!   The model must give exactly what Rust gives, errors included, and EthLib the same value, or
//!   an error where Rust gives one. Rust and EthLib differ on purpose on two kinds of input, and
//!   there EthLib's answer is checked too: an `active_fields` that is empty or ends with `false`,
//!   and the branch indices of the root.
//! * `schema_model_matches_validate`: the model of `Schema40::validate` against the Rust
//!   function on generated legal and illegal schemas, and the model of `is_compatible_with`
//!   against the Rust function on pairs of them.
//!
//! The Lean executable is `lean/.lake/build/bin/difftest-8526` (`lake build difftest-8526`); its
//! format is described in `lean/DiffTest8526.lean`.

use std::io::Write;
use std::process::{Command, Stdio};

use merkle::merkle8526::{
    calculate_merkle_root_40, get_branch_indices, gindex_depth_40, merkleize_40,
    merkleize_in_place_40, merkleize_progressive_40, mix_in_active_fields_40, mix_in_length_40,
    mix_in_selector_40, mix_in_union_selector_40, pack_bits_40, pack_bytes_40, shake256_pair_40,
    verify_merkle_proof_40, HashTreeRoot40, Merkle40Error, Node40, Schema40, Shake256_320Hasher,
    Uint256,
};
use merkle::verif_example_8526 as ex;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn coin(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
    fn node(&mut self) -> Node40 {
        self.bytes(40).try_into().unwrap()
    }
    fn nodes(&mut self, n: usize) -> Vec<Node40> {
        (0..n).map(|_| self.node()).collect()
    }
    fn u128(&mut self) -> u128 {
        ((self.next() as u128) << 64) | self.next() as u128
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn hex_or_dash(b: &[u8]) -> String {
    if b.is_empty() {
        "-".to_string()
    } else {
        hex(b)
    }
}

fn hex_nodes(nodes: &[Node40]) -> String {
    hex_or_dash(&nodes.concat())
}

fn nats<T: ToString>(values: &[T]) -> String {
    if values.is_empty() {
        "-".to_string()
    } else {
        values
            .iter()
            .map(T::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn limit(l: Option<usize>) -> String {
    l.map_or("-".to_string(), |l| l.to_string())
}

/// The model's answer for a Rust `Result`: the value, or `E:` and the error.
fn res<T>(r: Result<T, Merkle40Error>, f: impl Fn(&T) -> String) -> String {
    match r {
        Ok(v) => f(&v),
        Err(e) => format!("E:{e:?}"),
    }
}

/// A case: the line for Lean, the answer the model must give, and the one EthLib must give, or
/// `None` when the line only asks the model.
struct Case {
    line: String,
    model: String,
    spec: Option<String>,
}

/// A case answered by the model and by EthLib, which must give the same value, or an error
/// where Rust gives one.
fn both(line: String, model: String) -> Case {
    let spec = if model.starts_with("E:") {
        "E".to_string()
    } else {
        model.clone()
    };
    answers(line, model, spec)
}

/// A case with the answer of each side given apart.
fn answers(line: String, model: String, spec: String) -> Case {
    Case {
        line,
        model,
        spec: Some(spec),
    }
}

fn model_only(line: String, model: String) -> Case {
    Case {
        line,
        model,
        spec: None,
    }
}

/// Runs the Lean executable on the given lines and returns one answer per line.
fn lean(input: Vec<String>) -> Vec<String> {
    let exe = std::env::var("LEAN_DIFFTEST_8526").unwrap_or_else(|_| {
        format!(
            "{}/../lean/.lake/build/bin/difftest-8526",
            env!("CARGO_MANIFEST_DIR")
        )
    });
    let mut child = Command::new(exe)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("Lean executable not found: run `lake build difftest-8526` in ../lean");
    let mut stdin = child.stdin.take().unwrap();
    let text = input.join("\n") + "\n";
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    let out = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<String> = out.lines().map(str::to_string).collect();
    assert_eq!(
        lines.len(),
        input.len(),
        "the Lean executable did not answer every case"
    );
    lines
}

/// Runs the cases and counts the mismatches, printing the first ones, and the cases where exactly
/// one of Rust and EthLib must refuse the input.
fn compare(what: &str, cases: Vec<Case>) -> usize {
    let got = lean(cases.iter().map(|c| c.line.clone()).collect());
    let mut bad = 0;
    let (mut only_rust_refuses, mut only_ethlib_refuses) = (0, 0);
    for (case, got) in cases.iter().zip(&got) {
        let want = match &case.spec {
            Some(spec) => {
                match (case.model.starts_with("E:"), spec.starts_with('E')) {
                    (true, false) => only_rust_refuses += 1,
                    (false, true) => only_ethlib_refuses += 1,
                    _ => {}
                }
                format!("{}\t{}", case.model, spec)
            }
            None => case.model.clone(),
        };
        if want != *got {
            bad += 1;
            if bad <= 10 {
                println!(
                    "MISMATCH  {}\n    Rust:        {want}\n    Lean, EthLib: {got}",
                    case.line
                );
            }
        }
    }
    println!(
        "{what}: {} cases, {bad} mismatches (on purpose: {only_rust_refuses} inputs that only \
         Rust refuses, {only_ethlib_refuses} that only EthLib refuses)",
        cases.len()
    );
    bad
}

fn edge_nodes() -> Vec<Node40> {
    let mut nodes = vec![[0u8; 40], [0xff; 40]];
    let mut seq = [0u8; 40];
    for (i, b) in seq.iter_mut().enumerate() {
        *b = i as u8;
    }
    nodes.push(seq);
    nodes
}

fn bits_hex(bits: &[bool]) -> String {
    if bits.is_empty() {
        "-".to_string()
    } else {
        bits.iter().map(|&b| if b { '1' } else { '0' }).collect()
    }
}

/// `mix_in_active_fields_40`. EIP-7495: an empty configuration, or one that ends with `false`,
/// would hash as another one. Rust refuses both; EthLib's `mixInActiveFields40` only checks the
/// length, so it must give their root for up to 256 entries, and refuse any longer one.
fn active_fields_case(root: &Node40, bits: &[bool]) -> Case {
    let legal = bits.len() <= 256 && bits.last() == Some(&true);
    let result = mix_in_active_fields_40(root, bits);
    if !legal {
        assert_eq!(result, Err(Merkle40Error::InvalidActiveFields));
    }
    let spec = if bits.len() <= 256 {
        // Bit `i` of the word is entry `i`.
        let mut word = [0u8; 40];
        for (i, _) in bits.iter().enumerate().filter(|(_, &bit)| bit) {
            word[i / 8] |= 1 << (i % 8);
        }
        hex(&shake256_pair_40(root, &word))
    } else {
        "E:ACTIVE_FIELDS_WORD".to_string()
    };
    answers(
        format!("mixactive {} {}", hex(root), bits_hex(bits)),
        res(result, |r| hex(r)),
        spec,
    )
}

/// `get_branch_indices`, which must give exactly the indices of EthLib's `getBranchIndices`,
/// except for the root, at depth 0: its branch is empty for Rust, as for EthLib's `buildProof40`,
/// which does not call `getBranchIndices` for it, and `getBranchIndices` alone refuses it.
fn branch_case(index: u64) -> Case {
    let result = get_branch_indices(index);
    let spec = match index {
        0 => "E:NOT_A_GINDEX".to_string(),
        1 => {
            assert_eq!(result, Ok(vec![]));
            "E:ROOT_HAS_NO_BRANCH".to_string()
        }
        _ => nats(result.as_ref().expect("an index above 1 has a branch")),
    };
    answers(format!("branch {index}"), res(result, |v| nats(v)), spec)
}

/// Every entry point of the proofs, and the roots of the examples.
fn operation_cases(rng: &mut Rng) -> Vec<Case> {
    let mut cases = Vec::new();
    // The compression.
    let edges = edge_nodes();
    for a in &edges {
        for b in &edges {
            cases.push(both(
                format!("pair {} {}", hex(a), hex(b)),
                hex(&shake256_pair_40(a, b)),
            ));
        }
    }
    for _ in 0..2000 {
        let (a, b) = (rng.node(), rng.node());
        cases.push(both(
            format!("pair {} {}", hex(&a), hex(&b)),
            hex(&shake256_pair_40(&a, &b)),
        ));
    }
    // The zero hashes, from the table `build.rs` writes.
    for k in 0..=64 {
        let z = Shake256_320Hasher.zero_hash(k).unwrap();
        cases.push(both(format!("zero {k}"), hex(&z)));
    }
    // Bounded and progressive trees.
    for n in 0..=70usize {
        let chunks = rng.nodes(n);
        let mut limits = vec![
            None,
            Some(n),
            Some(n + 1),
            Some(n + rng.below(200) as usize),
            Some(1 << 40),
            Some(1 << 63),
            Some(usize::MAX),
        ];
        if n > 0 {
            limits.push(Some(n - 1));
            limits.push(Some(0));
        }
        for l in limits {
            cases.push(both(
                format!("merkleize {} {}", limit(l), hex_nodes(&chunks)),
                res(merkleize_40(&chunks, l), |r| hex(r)),
            ));
            let mut buf = chunks.clone();
            cases.push(both(
                format!("inplace {} {}", limit(l), hex_nodes(&chunks)),
                res(merkleize_in_place_40(&mut buf, l), |r| hex(r)),
            ));
        }
    }
    for n in (0..=90usize).chain([341, 342]) {
        let chunks = rng.nodes(n);
        cases.push(both(
            format!("progressive {}", hex_nodes(&chunks)),
            res(merkleize_progressive_40(&chunks), |r| hex(r)),
        ));
    }
    // Packing.
    for n in 0..=130 {
        let data = rng.bytes(n);
        cases.push(both(
            format!("packbytes {}", hex_or_dash(&data)),
            res(pack_bytes_40(&data), |c| hex_nodes(c)),
        ));
    }
    for num_bits in (0..=700usize).step_by(3).chain([319, 320, 321, 640, 641]) {
        let need = num_bits.div_ceil(8);
        for len in [need, need + 1, need.saturating_sub(1)] {
            let data = rng.bytes(len);
            cases.push(both(
                format!("packbits {num_bits} {}", hex_or_dash(&data)),
                res(pack_bits_40(&data, num_bits), |c| hex_nodes(c)),
            ));
        }
    }
    for n in 0..=30 {
        let mut values: Vec<u64> = (0..n).map(|_| rng.next()).collect();
        if n > 0 {
            values[0] = u64::MAX;
        }
        cases.push(both(
            format!("packu64 {}", nats(&values)),
            res(ex::pack_u64(&values), |c| hex_nodes(c)),
        ));
    }
    for n in 0..=20 {
        let mut values: Vec<u128> = (0..n).map(|_| rng.u128()).collect();
        if n > 0 {
            values[0] = u128::MAX;
        }
        cases.push(both(
            format!("packu128 {}", nats(&values)),
            res(ex::pack_u128(&values), |c| hex_nodes(c)),
        ));
    }
    for n in 0..=8 {
        let values: Vec<Uint256> = (0..n)
            .map(|_| Uint256(rng.bytes(32).try_into().unwrap()))
            .collect();
        let text = if values.is_empty() {
            "-".to_string()
        } else {
            values
                .iter()
                .map(|v| hex(&v.0))
                .collect::<Vec<_>>()
                .join(",")
        };
        cases.push(both(
            format!("packu256 {text}"),
            res(ex::pack_u256(&values), |c| hex_nodes(c)),
        ));
    }
    // Mix-ins.
    for _ in 0..20 {
        let root = rng.node();
        for n in [
            0,
            1,
            255,
            256,
            1 << 32,
            1 << 63,
            usize::MAX,
            rng.next() as usize,
        ] {
            cases.push(both(
                format!("mixlen {} {n}", hex(&root)),
                hex(&mix_in_length_40(&root, n)),
            ));
        }
    }
    let root = rng.node();
    for s in 0..=255u8 {
        cases.push(both(
            format!("mixsel {} {s}", hex(&root)),
            res(mix_in_selector_40(&root, s), |r| hex(r)),
        ));
        cases.push(both(
            format!("mixunion {} {s}", hex(&root)),
            res(mix_in_union_selector_40(&root, s), |r| hex(r)),
        ));
    }
    for n in (0..=260usize).chain(0..=20) {
        let mut bits: Vec<bool> = (0..n).map(|_| rng.coin(50)).collect();
        if n > 0 && rng.coin(70) {
            bits[n - 1] = true;
        }
        cases.push(active_fields_case(&rng.node(), &bits));
    }
    // Around the limit of 256 entries, ending with `true` and with `false`.
    for n in [1usize, 255, 256, 257, 300] {
        for last in [true, false] {
            let mut bits: Vec<bool> = (0..n).map(|_| rng.coin(50)).collect();
            bits[n - 1] = last;
            cases.push(active_fields_case(&rng.node(), &bits));
        }
    }
    // Generalized indices and proofs.
    let mut indices: Vec<u64> = vec![0, 1, 2, 3, 4, 7, 8, 1 << 62, 1 << 63, u64::MAX];
    for _ in 0..300 {
        let depth = rng.below(64);
        indices.push((1u64 << depth) | (rng.next() & ((1u64 << depth) - 1)));
    }
    for &index in &indices {
        cases.push(both(
            format!("depth {index}"),
            res(gindex_depth_40(index), |d| d.to_string()),
        ));
        cases.push(branch_case(index));
        let depth = if index == 0 {
            rng.below(3) as usize
        } else {
            63 - index.leading_zeros() as usize
        };
        for len in [depth, depth + 1, depth.saturating_sub(1)] {
            let leaf = rng.node();
            let proof = rng.nodes(len);
            let computed = calculate_merkle_root_40(&leaf, &proof, index);
            cases.push(both(
                format!("calc {} {index} {}", hex(&leaf), hex_nodes(&proof)),
                res(computed, |r| hex(r)),
            ));
            let roots = [computed.unwrap_or([0; 40]), rng.node()];
            for root in roots {
                cases.push(both(
                    format!(
                        "verify {} {index} {} {}",
                        hex(&leaf),
                        hex(&root),
                        hex_nodes(&proof)
                    ),
                    res(verify_merkle_proof_40(&leaf, &proof, index, &root), |b| {
                        b.to_string()
                    }),
                ));
            }
        }
    }
    // The roots of the examples.
    for _ in 0..200 {
        let a: [u64; 6] = core::array::from_fn(|_| rng.next());
        cases.push(both(
            format!("rootA {}", nats(&a)),
            res(ex::vector_a_root(&a), |r| hex(r)),
        ));
        let b: [u128; 5] = core::array::from_fn(|_| rng.u128());
        cases.push(both(
            format!("rootB {}", nats(&b)),
            res(ex::vector_b_root(&b), |r| hex(r)),
        ));
        let c: [u8; 73] = rng.bytes(73).try_into().unwrap();
        cases.push(both(
            format!("rootC {}", hex(&c)),
            res(ex::bitvector_c_root(&c), |r| hex(r)),
        ));
        let items: Vec<[u8; 80]> = (0..rng.below(6))
            .map(|_| rng.bytes(80).try_into().unwrap())
            .collect();
        cases.push(both(
            format!("rootD {}", hex_or_dash(&items.concat())),
            res(ex::list_d_root(&items), |r| hex(r)),
        ));
        let x = rng.next();
        cases.push(both(
            format!("rootE {x}"),
            res(ex::E { x }.hash_tree_root_40(), |r| hex(r)),
        ));
        let f: Vec<u64> = (0..rng.below(11)).map(|_| rng.next()).collect();
        cases.push(both(
            format!("rootF {}", nats(&f)),
            res(ex::list_f_root(&f), |r| hex(r)),
        ));
        cases.push(both(
            format!("rootG {x}"),
            res(ex::basic_g_root(x), |r| hex(r)),
        ));
        let u: [Uint256; 3] = core::array::from_fn(|_| Uint256(rng.bytes(32).try_into().unwrap()));
        cases.push(both(
            format!(
                "rootU256 {},{},{}",
                hex(&u[0].0),
                hex(&u[1].0),
                hex(&u[2].0)
            ),
            res(ex::vector_u256_root(&u), |r| hex(r)),
        ));
        let len = rng.below(102) as usize;
        let data = rng.bytes(len);
        cases.push(both(
            format!("rootBL {}", hex_or_dash(&data)),
            res(ex::byte_list_root(&data), |r| hex(r)),
        ));
        let num_bits = rng.below(611) as usize;
        let len = num_bits.div_ceil(8) + rng.below(2) as usize;
        let len = if rng.coin(10) {
            len.saturating_sub(2)
        } else {
            len
        };
        let bits = rng.bytes(len);
        cases.push(both(
            format!("rootBits {num_bits} {}", hex_or_dash(&bits)),
            res(ex::bitlist_root(&bits, num_bits), |r| hex(r)),
        ));
        let p: Vec<u64> = (0..rng.below(110)).map(|_| rng.next()).collect();
        cases.push(both(
            format!("rootPL {}", nats(&p)),
            res(ex::progressive_list_root(&p), |r| hex(r)),
        ));
        let (side, color) = (rng.next() as u16, rng.next() as u8);
        cases.push(both(
            format!("rootSquare {side} {color}"),
            res(ex::Square { side, color }.hash_tree_root_40(), |r| hex(r)),
        ));
        let (a, b) = (rng.next(), rng.next());
        cases.push(both(
            format!("rootOne {a}"),
            res(ex::One { a }.hash_tree_root_40(), |r| hex(r)),
        ));
        cases.push(both(
            format!("rootTwo {a} {b}"),
            res(ex::Two { a, b }.hash_tree_root_40(), |r| hex(r)),
        ));
        cases.push(both(
            format!("rootPair 1 {a}"),
            res(ex::Pair::One(ex::One { a }).hash_tree_root_40(), |r| hex(r)),
        ));
        cases.push(both(
            format!("rootPair 2 {a} {b}"),
            res(ex::Pair::Two(ex::Two { a, b }).hash_tree_root_40(), |r| {
                hex(r)
            }),
        ));
        cases.push(both(
            format!("rootMaybe 1 {side}"),
            res(ex::MaybeU16::Some(side).hash_tree_root_40(), |r| hex(r)),
        ));
    }
    cases.push(both(
        "rootMaybe 0".to_string(),
        res(ex::MaybeU16::None.hash_tree_root_40(), |r| hex(r)),
    ));
    cases
}

/// The test vectors of the EIP (A to G) and of `verif_example_8526.rs`, and the two compression
/// known answers of `keccak40.rs`.
fn vector_cases() -> Vec<Case> {
    let mut cases = Vec::new();
    let zero = [0u8; 40];
    let mut left = [0u8; 40];
    let mut right = [0u8; 40];
    for i in 0..40 {
        left[i] = i as u8;
        right[i] = (i + 40) as u8;
    }
    for (a, b) in [(zero, zero), (left, right)] {
        cases.push(both(
            format!("pair {} {}", hex(&a), hex(&b)),
            hex(&shake256_pair_40(&a, &b)),
        ));
    }
    let a = [1u64, 2, 3, 4, 5, 6];
    cases.push(both(
        format!("rootA {}", nats(&a)),
        res(ex::vector_a_root(&a), |r| hex(r)),
    ));
    let b = [1u128, 2, 3, 4, 5];
    cases.push(both(
        format!("rootB {}", nats(&b)),
        res(ex::vector_b_root(&b), |r| hex(r)),
    ));
    let mut c = [0u8; 73];
    for i in [0usize, 256, 320] {
        c[i / 8] |= 1 << (i % 8);
    }
    cases.push(both(
        format!("rootC {}", hex(&c)),
        res(ex::bitvector_c_root(&c), |r| hex(r)),
    ));
    let mut item = [0u8; 80];
    for (i, byte) in item.iter_mut().enumerate() {
        *byte = i as u8;
    }
    for items in [vec![item], vec![]] {
        cases.push(both(
            format!("rootD {}", hex_or_dash(&items.concat())),
            res(ex::list_d_root(&items), |r| hex(r)),
        ));
    }
    cases.push(both(
        "rootE 1".to_string(),
        res(ex::E { x: 1 }.hash_tree_root_40(), |r| hex(r)),
    ));
    cases.push(both(
        format!("rootF {}", nats(&a)),
        res(ex::list_f_root(&a), |r| hex(r)),
    ));
    cases.push(both(
        "rootG 1".to_string(),
        res(ex::basic_g_root(1), |r| hex(r)),
    ));
    let mut v0 = [0u8; 32];
    for (i, byte) in v0.iter_mut().enumerate() {
        *byte = i as u8;
    }
    let mut v2 = [0u8; 32];
    v2[0] = 7;
    let u = [Uint256(v0), Uint256([0xff; 32]), Uint256(v2)];
    cases.push(both(
        format!(
            "rootU256 {},{},{}",
            hex(&u[0].0),
            hex(&u[1].0),
            hex(&u[2].0)
        ),
        res(ex::vector_u256_root(&u), |r| hex(r)),
    ));
    let data: Vec<u8> = (0..81).collect();
    cases.push(both(
        format!("rootBL {}", hex(&data)),
        res(ex::byte_list_root(&data), |r| hex(r)),
    ));
    let mut bits = [0u8; 76];
    for i in [0usize, 255, 320] {
        bits[i / 8] |= 1 << (i % 8);
    }
    cases.push(both(
        format!("rootBits 321 {}", hex(&bits)),
        res(ex::bitlist_root(&bits, 321), |r| hex(r)),
    ));
    let values: Vec<u64> = (1..=30).collect();
    for n in [0, 6, 30] {
        cases.push(both(
            format!("rootPL {}", nats(&values[..n])),
            res(ex::progressive_list_root(&values[..n]), |r| hex(r)),
        ));
    }
    cases.push(both(
        "rootSquare 7 9".to_string(),
        res(ex::Square { side: 7, color: 9 }.hash_tree_root_40(), |r| {
            hex(r)
        }),
    ));
    cases.push(both(
        "rootPair 2 7 9".to_string(),
        res(
            ex::Pair::Two(ex::Two { a: 7, b: 9 }).hash_tree_root_40(),
            |r| hex(r),
        ),
    ));
    cases.push(both(
        "rootMaybe 1 258".to_string(),
        res(ex::MaybeU16::Some(0x0102).hash_tree_root_40(), |r| hex(r)),
    ));
    cases
}

#[test]
fn model_and_spec_match_rust() {
    let mut rng = Rng(0x8526_0000_5eed_0001);
    let mut cases = vector_cases();
    cases.extend(operation_cases(&mut rng));
    assert_eq!(
        compare("Aeneas model and EthLib vs Rust", cases),
        0,
        "the Lean side disagrees with Rust"
    );
}

/// A generated schema, as a `Schema40` (its parts leaked, to be `'static`) and as the tokens of
/// `lean/DiffTest8526.lean`.
fn leak<T>(x: T) -> &'static T {
    Box::leak(Box::new(x))
}

fn leak_slice<T>(v: Vec<T>) -> &'static [T] {
    Box::leak(v.into_boxed_slice())
}

const NAMES: [&str; 4] = ["a", "b", "c", "d"];

fn size(rng: &mut Rng) -> usize {
    [0, 1, 2, 3, 5, 8, 40, 41][rng.below(8) as usize]
}

fn gen_schema(rng: &mut Rng, depth: u32) -> (Schema40, String) {
    let leaf = depth == 0 || rng.coin(30);
    let kind = if leaf { rng.below(7) } else { 7 + rng.below(7) };
    match kind {
        0 => (Schema40::Bool, "B".to_string()),
        1 => {
            let n = [0, 1, 2, 3, 4, 8, 16, 32, 64][rng.below(9) as usize];
            (Schema40::Uint(n), format!("U {n}"))
        }
        2 => {
            let n = size(rng);
            (Schema40::ByteVector(n), format!("BV {n}"))
        }
        3 => {
            let n = size(rng);
            (Schema40::ByteList(n), format!("BL {n}"))
        }
        4 => {
            let n = size(rng);
            (Schema40::Bitvector(n), format!("V {n}"))
        }
        5 => {
            let n = size(rng);
            (Schema40::Bitlist(n), format!("L {n}"))
        }
        6 => (Schema40::ProgressiveBitlist, "PB".to_string()),
        7 => {
            let n = size(rng);
            let (e, t) = gen_schema(rng, depth - 1);
            (Schema40::Vector(leak(e), n), format!("VEC {n} {t}"))
        }
        8 => {
            let n = size(rng);
            let (e, t) = gen_schema(rng, depth - 1);
            (Schema40::List(leak(e), n), format!("LIST {n} {t}"))
        }
        9 => {
            let (e, t) = gen_schema(rng, depth - 1);
            (Schema40::ProgressiveList(leak(e)), format!("PL {t}"))
        }
        10 => {
            let n = rng.below(4) as usize;
            let (fields, t) = gen_fields(rng, depth, n);
            (
                Schema40::Container(fields),
                format!("C {} {t}", fields.len()),
            )
        }
        11 => {
            let mut active: Vec<bool> = (0..rng.below(6)).map(|_| rng.coin(60)).collect();
            if rng.coin(80) {
                if let Some(last) = active.last_mut() {
                    *last = true;
                }
            }
            if rng.coin(2) {
                active = vec![true; 257];
            }
            let mut count = active.iter().filter(|&&b| b).count();
            if rng.coin(10) {
                count += 1;
            }
            let (fields, t) = gen_fields(rng, depth, count.min(6));
            (
                Schema40::ProgressiveContainer {
                    active_fields: leak_slice(active.clone()),
                    fields,
                },
                format!(
                    "PC {} {} {} {t}",
                    active.len(),
                    active
                        .iter()
                        .map(|&b| if b { "1" } else { "0" })
                        .collect::<Vec<_>>()
                        .join(" "),
                    fields.len()
                ),
            )
        }
        12 => {
            let n = if rng.coin(3) {
                129
            } else {
                rng.below(5) as usize
            };
            let mut options = Vec::new();
            let mut tokens = Vec::new();
            for i in 0..n {
                if (i == 0 && rng.coin(50)) || rng.coin(5) {
                    options.push(None);
                    tokens.push("N".to_string());
                } else {
                    let (s, t) = gen_schema(rng, depth - 1);
                    options.push(Some(leak(s)));
                    tokens.push(t);
                }
            }
            (
                Schema40::Union(leak_slice(options)),
                format!("UN {n} {}", tokens.join(" ")),
            )
        }
        _ => {
            let n = rng.below(4) as usize;
            let mut options = Vec::new();
            let mut tokens = Vec::new();
            // Related options: often the same base, so that they are compatible.
            let (base, base_t) = gen_schema(rng, depth - 1);
            for _ in 0..n {
                let sel = [0u8, 1, 2, 3, 3, 127, 128, 200][rng.below(8) as usize];
                let (s, t) = if rng.coin(50) {
                    (base, base_t.clone())
                } else {
                    gen_schema(rng, depth - 1)
                };
                options.push((sel, leak(s) as &'static Schema40));
                tokens.push(format!("{sel} {t}"));
            }
            (
                Schema40::CompatibleUnion(leak_slice(options)),
                format!("CU {n} {}", tokens.join(" ")),
            )
        }
    }
}

type Fields = &'static [(&'static str, &'static Schema40)];

fn gen_fields(rng: &mut Rng, depth: u32, n: usize) -> (Fields, String) {
    let mut fields = Vec::new();
    let mut tokens = Vec::new();
    for _ in 0..n {
        let name = NAMES[rng.below(4) as usize];
        let (s, t) = gen_schema(rng, depth.saturating_sub(1));
        fields.push((name, leak(s) as &'static Schema40));
        tokens.push(format!("{name} {t}"));
    }
    (leak_slice(fields), tokens.join(" "))
}

/// The schemas of the examples, and hand-picked ones around the compatibility rules.
fn fixed_schemas() -> Vec<(Schema40, String)> {
    use merkle::merkle8526::SszSchema40;
    vec![
        (ex::E::SCHEMA_40, "C 1 x U 8".to_string()),
        (
            ex::Square::SCHEMA_40,
            "PC 3 1 0 1 2 side U 2 color U 1".to_string(),
        ),
        (ex::One::SCHEMA_40, "PC 1 1 1 a U 8".to_string()),
        (ex::Two::SCHEMA_40, "PC 2 1 1 2 a U 8 b U 8".to_string()),
        (
            ex::Pair::SCHEMA_40,
            "CU 2 1 PC 1 1 1 a U 8 2 PC 2 1 1 2 a U 8 b U 8".to_string(),
        ),
        (ex::MaybeU16::SCHEMA_40, "UN 2 N U 2".to_string()),
    ]
}

#[test]
fn schema_model_matches_validate() {
    let mut rng = Rng(0x8526_0000_5eed_0002);
    let mut schemas = fixed_schemas();
    for _ in 0..6000 {
        schemas.push(gen_schema(&mut rng, 3));
    }
    let mut cases = Vec::new();
    let mut verdicts = [0usize; 2];
    for (s, t) in &schemas {
        let r = s.validate();
        verdicts[r.is_ok() as usize] += 1;
        cases.push(model_only(
            format!("validate {t}"),
            res(r, |_| "Ok".to_string()),
        ));
    }
    let mut compatible = [0usize; 2];
    for i in 0..schemas.len() {
        let j = if rng.coin(50) {
            i
        } else {
            rng.below(schemas.len() as u64) as usize
        };
        let (a, ta) = &schemas[i];
        let (b, tb) = &schemas[j];
        let r = a.is_compatible_with(b);
        compatible[r as usize] += 1;
        cases.push(model_only(format!("compat {ta} {tb}"), r.to_string()));
    }
    println!(
        "schemas: {} legal, {} illegal; pairs: {} compatible, {} not",
        verdicts[1], verdicts[0], compatible[1], compatible[0]
    );
    assert_eq!(
        compare("Schema40 model vs Rust", cases),
        0,
        "the model of Schema40::validate disagrees with Rust"
    );
}
