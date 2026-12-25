# libssz

[![CI](https://github.com/lambdaclass/libssz/actions/workflows/ci.yml/badge.svg)](https://github.com/lambdaclass/libssz/actions/workflows/ci.yml)
[![Verification](https://github.com/lambdaclass/libssz/actions/workflows/verification.yml/badge.svg)](https://github.com/lambdaclass/libssz/actions/workflows/verification.yml)
[![Kernels](https://github.com/lambdaclass/libssz/actions/workflows/kernels.yml/badge.svg)](https://github.com/lambdaclass/libssz/actions/workflows/kernels.yml)
[![Lean 4 Proofs](https://img.shields.io/badge/lean%204-1126%20theorems-2ea44f)](./verification/README.md)
[![crates.io](https://img.shields.io/crates/v/libssz.svg)](https://crates.io/crates/libssz)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](./LICENSE-MIT)
[![Rust](https://img.shields.io/badge/rust-edition%202021-orange.svg)](./Cargo.toml)

**libssz** is a pure-Rust, `no_std + alloc`-first [Simple Serialize (SSZ)](https://github.com/ethereum/consensus-specs/blob/v1.7.0-alpha.13/ssz/simple-serialize.md) codec and SIMD SHA-256 Merkleizer for Ethereum consensus clients and zkVM guests, split into four crates. It encodes directly into the output buffer, picks an AVX-512, AVX2, SHA-NI or NEON kernel at runtime, and checks the Lean translation of its Rust code with 1,126 Lean 4 theorems against Ethereum's [EthLib](https://github.com/ethereum/EthLib) specification.

[At a Glance](#at-a-glance) · [Why libssz?](#why-libssz) · [Benchmarks](#benchmarks) · [Key Features](#key-features) · [Try It Locally](#try-it-locally) · [Verification](#correctness-safety--formal-verification) · [Further Reading](#further-reading)

## At a Glance

| Metric | Result | Context |
| --- | --- | --- |
| **Merkle tree, 65,536 leaves** | `922 µs`, **2.06×** faster than `hashtree`'s default (`1,901 µs`) | 46% less time than before #94 (`1,713 µs`); `13.8 ns/hash` at 1,024 pairs. One core, AMD Ryzen 7 9700X (Zen 5) |
| **Mainnet Fulu state root** | `2.56 ms` (1 thread), `1.07 ms` (16 threads) | `hashtree`: `3.72 ms` / `1.79 ms`. Median of 194 consecutive blocks on a 321 MB state; 100% of state roots matched |
| **`BeaconState` codec** | **1.5×–2.9×** faster than Lighthouse's `ethereum_ssz`, **19×–506×** faster than `ssz_rs` 0.9 | Lighthouse range: 100K–1M validators, excluding the irregular M3 Max encode series (see [Benchmarks](#benchmarks)); `ssz_rs` range: 16K–1M. Apple M3 Max and AMD Ryzen 9 9950X3D |
| **`Vec<u64>` bulk codec** | **3.7×–15×** faster than Lighthouse | 1K–100K elements, zero `unsafe` |
| **`no_std + alloc` and zkVMs** | Checked in CI for `thumbv7m-none-eabi` and `riscv64imac-unknown-none-elf` | Pluggable `Sha256Hasher`; no runtime `sha2` dependency without default features |
| **Formal verification** | `1,126` Lean 4 theorems against EthLib, zero `sorry` | Standard axioms only; `14` more theorems cross-check the x86 models against Kraken; CI checks that the extracted model matches the Rust code |
| **Conformance and safety** | `63,385` consensus spec vectors, 9 forks (`phase0`–`heze`); `0` `unsafe` blocks in the codec, types and derive crates | `19` fuzz targets; `29,730` x86-64 and `3,891` AArch64 instruction difftests; `10` production `unsafe` blocks in `libssz-merkle` |

## Why libssz?

Two clients that disagree on one offset or one bitlist delimiter disagree on block validity, and consensus splits. Merkleization is on the same path: hashing node pairs one at a time can dominate the beacon state transition. A zkVM guest adds its own constraints, since it has no `std` and relies on a SHA-256 precompile. libssz addresses these with four mechanisms:

- **Direct-write encoding.** `ContainerEncoder` reserves the fixed part, appends variable fields after it and patches the offsets in place, without a second buffer ([`encode.rs`](./crates/ssz/src/encode.rs)).
- **Level-at-a-time hashing.** `hash_layer` hashes a whole tree level in groups of up to 16 pairs, with the kernel chosen from the CPU's features ([`x86.rs`](./crates/ssz-merkle/src/x86.rs)).
- **Pluggable SHA-256.** Merkleization takes any `Sha256Hasher`, a trait with one required method ([`ssz-merkle/src/lib.rs`](./crates/ssz-merkle/src/lib.rs)).
- **Bounds enforced by the types.** `SszList<T, N>` and the other collections check their limits on construction and decode, so encoding and hashing return no `Result` ([`ssz-types/src/lib.rs`](./crates/ssz-types/src/lib.rs)).

### How It Compares Architecturally

| | libssz | Lighthouse (`ethereum_ssz` 0.10, `tree_hash` 0.12) | `ssz_rs` 0.9 | `hashtree` 0.2.6 |
| --- | --- | --- | --- | --- |
| **Scope** | Codec and Merkleization | Codec and Merkleization | Codec and Merkleization | Merkle hashing only |
| **SHA-256 dispatch** | AVX-512, AVX2, SHA-NI, NEON; up to 16 pairs at once | `sha2` or `ring`, depending on target and CPU; one hash at a time | `sha2` crate; one hash at a time | Assembly for AVX-512, AVX2, SHA-NI, NEON and others; up to 16 pairs at once |
| **`no_std + alloc` and zkVM hasher** | Yes, with a pluggable `Sha256Hasher` | `std`; hasher not pluggable | `no_std` supported; hasher not pluggable | C and assembly behind a `std` Rust binding |
| **EIP-7495 / EIP-7916 progressive types** | Yes | Not in these versions | Not in 0.9 | Not applicable |
| **Formal verification** | 1,126 Lean 4 theorems against EthLib | None that we know of | None that we know of | None that we know of |
| **Production mileage and ecosystem breadth** | Least of the four: `0.3.0` on crates.io, `v1.0.0-rc.1` pre-release | **Ahead of libssz:** multi-year Mainnet production in Lighthouse and downstream Rust tooling | Used by several Rust Ethereum projects | **Ahead of libssz:** a dependency of the Prysm client, usable from C, Go, Nim and Rust |

## Benchmarks

### 1. Merkle Layer & Mainnet State Root Throughput (vs hashtree)

AMD Ryzen 7 9700X (Zen 5), Rust 1.98, one core, with two nodes running on the same machine. Times are medians of interleaved rounds, and every kernel's output was checked. The baseline is [`hashtree`](https://github.com/OffchainLabs/hashtree) 0.2.6: "default" uses SHA-NI on any CPU that has it, and "best mix" combines its AVX-512 for groups of 16 pairs with its SHA-NI for the rest, which it does not do by itself.

`hashtree` is not a dependency in [`benches/Cargo.toml`](./benches/Cargo.toml): these numbers come from the Zen 5 comparison harness of [#94](https://github.com/lambdaclass/libssz/pull/94). To time `libssz-merkle` alone on your machine (`hash_nodes`, and `merkleize` on trees of up to 65,537 chunks), run `cargo bench -p ssz-bench --bench merkle`.

| Workload | `libssz` before AVX (SHA-NI only) | `libssz` (`main`) | `hashtree` default | `hashtree` best mix |
| --- | --- | --- | --- | --- |
| 1 pair (ns/hash) | 32.9 | **29.8** | 30.1 | 30.1 |
| 2 pairs, a tie (ns/hash) | 28.2 | 28.7 | 28.9 | 28.4 |
| 3 pairs (ns/hash) | 30.0 | **27.2** | 28.3 | 28.7 |
| 8 pairs (ns/hash) | 26.1 | **26.1** | 29.0 | 29.2 |
| 9 pairs (ns/hash) | 28.1 | **24.8** | 28.9 | 28.9 |
| 16 pairs (ns/hash) | 26.2 | **14.1** | 29.1 | 15.0 |
| 32 pairs (ns/hash) | 26.3 | **14.0** | 29.1 | 15.7 |
| 1,024 pairs (ns/hash) | 26.1 | **13.8** | 29.0 | 15.0 |
| Tree of 256 leaves | 6.73 µs | **3.88 µs** | 7.44 µs | 4.11 µs |
| Tree of 4,096 leaves | 107 µs | **57 µs** | 119 µs | 62 µs |
| Tree of 65,536 leaves | 1,713 µs | **922 µs** | 1,901 µs | 996 µs |

- **AVX2 only (no SHA-NI, no AVX-512):** `48.7 ns/hash` against `52.8 ns/hash` for `hashtree`'s AVX2 at 1,024 pairs, and `211 ns/hash` (falling back to `sha2` for a single pair) against `319 ns/hash` for `hashtree` at one pair ([#94](https://github.com/lambdaclass/libssz/pull/94), before `60d4a98`).
- **Builds with `-Ctarget-cpu=x86-64-v3`:** [#93](https://github.com/lambdaclass/libssz/pull/93) fixed a slow single-pair SHA-NI path on AMD Zen 2: `hash_nodes` went from `4,707` to `52 ns/hash`, and `merkleize` of 3 chunks with a limit of 2^40 from `4,581` to `71 ns/hash`. CI's `Test (optimized, x86-64-v3)` job runs a regression test that catches the slowdown on CPUs that exhibit it.

State roots of 194 consecutive Mainnet Fulu blocks (era 1874, 321 MB state) in [`ethlambda`](https://github.com/lambdaclass/ethlambda), on the same machine. Every state root matched the chain's. Medians in ms:

| State root (1 thread / 16 threads) | `hashtree` | `libssz` before AVX | `libssz` (`main`) |
| --- | --- | --- | --- |
| After a block | 3.72 / 1.79 | 3.54 / 1.36 | **2.56 / 1.07** |
| After an epoch's first block | 36.4 / 4.75 | 26.8 / 3.99 | **23.0 / 3.29** |
| Full state, uncached | 1,359 / 142 | 774 / 91 | **755** / 86 |

**Limits of the Merkle numbers:**
- Zen 5 is the only AVX-512 CPU measured. Zen 4, Ice Lake and Sapphire Rapids have lower 512-bit throughput: there, `llvm-mca` estimates about 10% fewer cycles for `hashtree`'s hand-written AVX-512 assembly than for libssz's intrinsics. The 9-pair AVX-512 threshold was also tuned on Zen 5.
- The `main` columns were measured on #94, just before #93 merged. #93 adds about 3 ns to a single pair in builds without AVX2 (measured on Zen 2), so the 1-pair lead may not hold.
- In the state root table, the `hashtree` column is a build with `hashtree` in the tree lists and an older libssz elsewhere, and the "before AVX" column comes from an earlier session. The 16-thread full state varied by several milliseconds between runs, so its `86` is not marked as a lead.

### 2. Codec & BeaconState Benchmarks (vs Lighthouse & ssz_rs)

Reproduce with `cargo bench --bench differential`, which compares against Lighthouse (`ethereum_ssz` 0.10, `tree_hash` 0.12) and `ssz_rs` 0.9, in release mode with thin LTO. In [`differential.rs`](./benches/benches/differential.rs), the Lighthouse and `ssz_rs` sides of `BeaconBlockHeader` are hand-written helpers, not their derive macros. The `hash_tree_root` (HTR) rows hash a single chunk, so they run no SHA-256; for multi-chunk roots, run `cargo bench --bench differential -- diff/htr/beacon_state` (`differential.rs` clones the `BeaconState` inside the `ssz_rs` timing loop, which inflates `ssz_rs`'s HTR time).

**AMD Ryzen 9 9950X3D (x86-64)**

| Operation | libssz | Lighthouse | `ssz_rs` | vs Lighthouse | vs `ssz_rs` |
| --- | --- | --- | --- | --- | --- |
| Encode `u64` / `[u8; 32]` | 3.39 ns / 3.47 ns | 11.0 ns / 11.1 ns | 11.1 ns / 539 ns | **3.2× / 3.2×** | **3.3× / 155×** |
| Encode `BeaconBlockHeader` | 10.1 ns | 84.2 ns | 1.71 µs | **8.4×** | **170×** |
| Encode `Vec<u64>` (1K / 100K) | 58.6 ns / 9.20 µs | 400 ns / 35.8 µs | 23.9 µs / 2.36 ms | **6.8× / 3.9×** | **407× / 257×** |
| Decode `u64` / `[u8; 32]` | 315 ps / 3.2 ns | 317 ps / 3.4 ns | 317 ps / 72 ns | ~1× | ~1× / **23×** |
| Decode `BeaconBlockHeader` | 8.96 ns | **7.08 ns** | 196 ns | 0.8× | **22×** |
| Decode `Vec<u64>` (1K / 100K) | 55.7 ns / 9.24 µs | 843 ns / 59.7 µs | 591 ns / 31.8 µs | **15× / 6.5×** | **11× / 3.4×** |
| Encode `BeaconState` (16K / 100K / 300K / 1M) | 148 µs / 450 µs / 3.22 ms / 10.1 ms | 160 µs / 773 µs / 6.21 ms / 20.3 ms | 74.9 ms / 201 ms / 513 ms / 1.58 s | ~1× / **1.7× / 1.9× / 2.0×** | **506× / 446× / 159× / 156×** |
| Decode `BeaconState` (16K / 100K / 300K / 1M) | 72.5 µs / 313 µs / 2.74 ms / 9.27 ms | 185 µs / 908 µs / 4.18 ms / 13.9 ms | 6.83 ms / 20.5 ms / 55.2 ms / 172 ms | **2.6× / 2.9× / 1.5× / 1.5×** | **94× / 66× / 20× / 19×** |
| HTR `bool` / `u64` / `[u8; 32]` (1 chunk) | 2.24 ns / 2.36 ns / 2.79 ns | 2.20 ns / 2.10 ns / 2.79 ns | 2.30 ns / 33.0 ns / 57.8 ns | ~1× | ~1× / **14× / 21×** |

**Apple M3 Max (ARM)**

| Operation | libssz | Lighthouse | `ssz_rs` | vs Lighthouse | vs `ssz_rs` |
| --- | --- | --- | --- | --- | --- |
| Encode `bool` / `u64` / `[u8; 32]` | 214 ps / 235 ps / 4.1 ns | 3.9 ns / 4.0 ns / 4.2 ns | 29 ns / 29 ns / 30 ns | **18× / 17×** / ~1× | **135× / 123× / 7.3×** |
| Encode `BeaconBlockHeader` | 13.7 ns | 113 ns | 1.8 µs | **8.2×** | **131×** |
| Encode `Vec<u64>` (1K / 100K) | 118 ns / 10.4 µs | 433 ns / 56 µs | 14 µs / 1.5 ms | **3.7× / 5.4×** | **119× / 144×** |
| Decode `bool` / `u64` / `[u8; 32]` | 430 ps / 461 ps / 4.1 ns | 430 ps / 461 ps / 3.8 ns | 432 ps / 480 ps / 66 ns | ~1× | ~1× / ~1× / **16×** |
| Decode `BeaconBlockHeader` | 12.7 ns | 12.3 ns | 207 ns | ~1× | **16×** |
| Decode `Vec<u64>` (1K / 100K) | 123 ns / 10.3 µs | 1.23 µs / 154 µs | 780 ns / 112 µs | **10× / 15×** | **6.3× / 10.9×** |
| Encode `BeaconState` (16K / 100K / 300K / 1M) | 808 µs / 654 µs / 11.9 ms / 5.67 ms | **756 µs** / 5.61 ms / 18.0 ms / 19.0 ms | 75.1 ms / 215 ms / 551 ms / 1.73 s | 0.94× / **8.6× / 1.5× / 3.4×** | **93× / 329× / 46× / 305×** |
| Decode `BeaconState` (16K / 100K / 300K / 1M) | 123 µs / 539 µs / 1.51 ms / 4.94 ms | 237 µs / 804 µs / 2.23 ms / 7.22 ms | 9.16 ms / 28.4 ms / 76.1 ms / 230 ms | **1.9× / 1.5× / 1.5× / 1.5×** | **74× / 53× / 50× / 47×** |
| HTR `bool` / `u64` / `[u8; 32]` (1 chunk) | 3.1 ns / 3.1 ns / 3.6 ns | 3.2 ns / 3.2 ns / 3.6 ns | 3.2 ns / 48.6 ns / 88.3 ns | ~1× | ~1× / **15.7× / 24.5×** |

- **Where libssz leads:** `BeaconState` encode and decode at 100K–1M validators (`1.5×–8.6×` vs Lighthouse; `19×–506×` vs `ssz_rs` from 16K up), bulk `Vec<u64>` (`3.7×–15×` vs Lighthouse) and `BeaconBlockHeader` encode (`8.2×–8.4×`).
- **Where Lighthouse leads or ties:** `BeaconState` encode at 16K validators on the M3 Max (`756 µs` vs `808 µs`, `0.94×`), `BeaconBlockHeader` decode on x86-64 (`7.08 ns` vs `8.96 ns`, `0.8×`), single-primitive decode and 1-chunk HTR (`~1×`), and years of Mainnet production in Lighthouse and downstream Rust tooling.
- **One outlier:** the M3 Max `BeaconState` encode times do not grow with the validator count (100K is faster than 16K, and 1M faster than 300K), so treat its `8.6×` with caution. Every other 100K–1M ratio against Lighthouse is between `1.5×` and `3.4×`.

## Key Features

- **Direct-write codec without `unsafe`.** Containers with variable fields go through `ContainerEncoder`; all-fixed containers skip it for field-by-field code from the derive macro. Slices of integers, `[u8; N]` and derived fixed-size containers encode and decode in bulk.
- **Runtime SIMD dispatch.** With `std`, `Sha2Hasher` detects the CPU's features once and picks a kernel for each tree level, as in the table below.
- **`no_std + alloc` and zkVM hashers.** Implement `Sha256Hasher::hash`, and override `hash_layer_in_place`, `hash_layer` or `hash_pair` if your precompile takes batches. Without default features, `sha2` is only a build dependency, used to generate the zero-hash table.
- **SSZ through Heze.** Basic types, vectors, lists, bitfields, containers and unions, plus EIP-7495 progressive containers, EIP-7916 progressive lists and bitlists, and optional `ethereum-types` support (`ethereum_types` feature). The crates do not provide a `CompatibleUnion` type.
- **Const generics instead of `typenum`.** Bounds are literals: `SszList<u64, 1024>`, `SszBitvector<64>`.

| CPU | Groups of pairs | Remainder and single pairs |
| --- | --- | --- |
| x86-64 with AVX-512 (F and BW) and SHA-NI | AVX-512, 16 at a time, from 9 pairs on | SHA-NI |
| x86-64 with SHA-NI, no AVX-512 | SHA-NI, up to 4 at a time | SHA-NI (1, 2 or 3 pairs) |
| x86-64 with AVX-512, no SHA-NI | AVX-512, from 2 pairs on | `sha2` crate |
| x86-64 with AVX2 only | AVX2, 8 at a time, from 2 pairs on | `sha2` crate |
| Little-endian AArch64 with `FEAT_SHA256` | NEON SHA-256, up to 4 at a time | NEON SHA-256 (1 or 2 pairs) |
| Any other CPU, or `no_std` | None | `sha2` crate (`sha2-backend` feature) or your `Sha256Hasher` |

## Try It Locally

crates.io is at `0.3.0` (`cargo add libssz libssz-derive libssz-merkle libssz-types`), which predates the SIMD kernels, the `unsafe`-free codec and the Lean proofs. This README describes `main`, packaged as the [`v1.0.0-rc.1`](https://github.com/lambdaclass/libssz/releases/tag/v1.0.0-rc.1) pre-release on GitHub:

```bash
# std: SIMD kernels and Sha2Hasher
cargo add --git https://github.com/lambdaclass/libssz --tag v1.0.0-rc.1 \
  libssz libssz-derive libssz-merkle libssz-types
# no_std + alloc: bring your own Sha256Hasher, or also enable libssz-merkle/sha2-backend
cargo add --git https://github.com/lambdaclass/libssz --tag v1.0.0-rc.1 \
  --no-default-features --features libssz/alloc,libssz-merkle/alloc,libssz-types/alloc \
  libssz libssz-derive libssz-merkle libssz-types
```

Encode, decode and hash a container, and an EIP-7495 progressive container:

```rust
use libssz::{SszDecode, SszEncode};
use libssz_derive::{HashTreeRoot, SszDecode, SszEncode};
use libssz_merkle::{HashTreeRoot, Sha2Hasher};
use libssz_types::{ProgressiveBitlist, SszList};

#[derive(SszEncode, SszDecode, HashTreeRoot)]
struct BeaconBlockHeader {
    slot: u64,
    proposer_index: u64,
    parent_root: [u8; 32],
    state_root: [u8; 32],
    body_root: [u8; 32],
}

#[derive(SszEncode, SszDecode, HashTreeRoot)]
#[ssz(progressive_container, active_fields = [1, 0, 1, 0, 1])]
struct ProgressiveExample {
    a: u8,                 // active_fields[0]
    b: SszList<u16, 123>,  // active_fields[2]
    c: ProgressiveBitlist, // active_fields[4]
}

fn main() {
    let header = BeaconBlockHeader {
        slot: 1, proposer_index: 7,
        parent_root: [1; 32], state_root: [2; 32], body_root: [3; 32],
    };
    let bytes = header.to_ssz();
    let decoded = BeaconBlockHeader::from_ssz_bytes(&bytes).unwrap();
    assert_eq!(bytes.len(), 112);
    assert_eq!(decoded.hash_tree_root(&Sha2Hasher), header.hash_tree_root(&Sha2Hasher));

    let mut c = ProgressiveBitlist::new();
    c.push(true);
    let example = ProgressiveExample { a: 1, b: vec![2, 3].try_into().unwrap(), c };
    let decoded = ProgressiveExample::from_ssz_bytes(&example.to_ssz()).unwrap();
    assert_eq!(decoded.hash_tree_root(&Sha2Hasher), example.hash_tree_root(&Sha2Hasher));
}
```

In a zkVM guest, route SHA-256 to the precompile:

```rust
#![no_std]
use libssz_merkle::{HashTreeRoot, Sha256Hasher};

struct ZkSha256;
impl Sha256Hasher for ZkSha256 {
    fn hash(&self, data: &[u8]) -> [u8; 32] {
        zkvm_sha256(data) // your zkVM's SHA-256 precompile
    }
}

fn pubkey_root(pubkey: &[u8; 48]) -> [u8; 32] {
    pubkey.hash_tree_root(&ZkSha256) // two chunks, one call to the precompile
}
```

Examples, tests, benchmarks and proofs, from a clone of this repository:

```bash
cargo run -p ssz-examples --bin basic_types  # or containers, collections, no_std_usage
make test                    # unit, integration and property tests
make test-alloc              # the same tests with only the alloc feature
make spec-tests              # consensus spec vectors (downloads about 1.25 GB)
make bench                   # Criterion benchmarks, including Lighthouse and ssz_rs
make -C verification proofs  # check the 1,126 theorems (first run: see verification/README.md)
```

| Crate | Role | Production `unsafe` blocks |
| --- | --- | --- |
| [`libssz`](./crates/ssz) | `SszEncode` and `SszDecode`, basic types, container codec | `0` |
| [`libssz-types`](./crates/ssz-types) | `SszVector`, `SszList`, `SszBitvector`, `SszBitlist`, `ProgressiveList`, `ProgressiveBitlist` | `0` |
| [`libssz-merkle`](./crates/ssz-merkle) | `HashTreeRoot`, `Sha256Hasher`, `merkleize`, SHA-256 kernels | `10` |
| [`libssz-derive`](./crates/ssz-derive) | `#[derive(SszEncode, SszDecode, HashTreeRoot)]` | `0` |

## Correctness, Safety & Formal Verification

**Lean 4 proofs against EthLib.** [Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust code to Lean, and `1,126` theorems about that translation cover its equivalence with EthLib, as well as collection invariants, panic bounds and [proven divergences](#known-limitations--trusted-base), with zero `sorry` and only Lean's standard axioms. On changes under `crates/` or `verification/`, CI runs `make -C verification proofs` and extracts the Rust code again and fails if the committed Lean model differs ([`check_extraction.py`](./verification/scripts/check_extraction.py)). By area:
- **Codec and types:** basic types, lists and vectors, `SszList`, `SszVector`, bitfields, EIP-7916 `ProgressiveList` and `ProgressiveBitlist`, and `ethereum_types`.
- **Containers:** `Validator`, `Attestation`, `ExecutionPayload` and others; the codec and root of the EIP-7495 container `ExecutionPayloadBid`, and the roots of the other progressive examples; for phase0 `BeaconBlock` and `BeaconState`, only `hash_tree_root`.
- **Merkle tree and kernels:** `merkleize`, `pack`, `mix_in_length` and `mix_in_active_fields`; the SHA-NI, AVX2 and AVX-512 kernels with the dispatch between them; and the AArch64 NEON kernel.

**Kraken x64 cross-check.** `14` more theorems prove 6 of the 8 SHA-NI instruction models equal to [Kraken](https://github.com/AeneasVerif/kraken)'s independent x64 semantics, without `bv_decide` or `native_decide`. The 29 AVX2 and AVX-512 models are checked by `difftest-merkle/` instead.

**Differential, kernel and planted-bug checks:**
- `verification/difftest/` runs the Rust code against the Lean model, EthLib and libssz before the verification rewrite (`f6c22eb`).
- `verification/difftest-merkle/` runs the CPU's instructions against their Lean models: `29,730` x86-64 cases on a Zen 5 and `3,891` AArch64 cases on an Apple M4 Max, with `0` mismatches.
- The `Kernels` workflow tests three CPUs emulated with Intel SDE (SHA-NI + AVX2 + AVX-512, AVX2 + AVX-512, AVX2 only), runs Miri, and checks that the AVX-512 kernel does not spill vectors to the stack ([`check_spills.py`](./verification/scripts/check_spills.py)).
- [`planted_bugs.py`](./verification/scripts/planted_bugs.py) plants `24` bugs in the kernels, their Lean model and the instruction models. The tests or the proofs catch `24/24`, and CI repeats the check weekly. Another 17, planted by hand in the SHA-NI models, were also caught.

**Spec tests, property tests and fuzzing.** `63,385` official consensus spec vectors (`v1.7.0-alpha.13`) cover 9 forks (`phase0`–`heze`) in the `general`, `mainnet` and `minimal` suites. `ephyra` property tests check canonical decoding, roots against a naive `sha2` reference, collection state machines, and a three-way comparison with Lighthouse and `ssz_rs`. `fuzz/` has `19` libFuzzer targets, `4` of them differential.

### Known Limitations & Trusted Base

- **4 GiB boundary (proven divergence).** Encoding a value of 4 GiB or more truncates its `as u32` offsets, and decoding does not cap the total input length at 2^32 bytes. EthLib rejects both ([details](./verification/README.md#divergences-from-the-specification-proven)).
- **Progressive bitlists past `usize::MAX` bits (proven divergence).** libssz rejects them; EthLib has no bound.
- **Proof scope.** Container proofs cover the code that the derive macro generates for the `verif_example.rs` files, not the macro itself. `BeaconBlock` and `BeaconState` (phase0) have proofs only for `hash_tree_root`, and `ExecutionPayloadBid` is the only progressive container with a proven codec. Unions and zero-length vectors are [out of scope](./verification/README.md#out-of-scope).
- **CI scope.** The `Verification` workflow runs the x86-64 part of `difftest-merkle/` on an emulated CPU. The rest of `make -C verification difftest`, and `make -C verification kraken-crosscheck`, are run by hand.
- **Trusted computing base.** EthLib itself and the theorem statements; the Lean kernel; Charon and Aeneas; one rewrite of Charon's LLBC output ([`patch_active_fields.py`](./verification/scripts/patch_active_fields.py)); the linking of declarations across the crates' extractions ([`link.py`](./verification/scripts/link.py)); the hand-written models of CPU instructions, `core`/`alloc` functions, `SmallVec` and `ethereum-types`; runtime CPU detection (`x86::Cpu::detect()`, `shani::available()`, `neon::available()`); and the `sha2` crate wherever no kernel runs (`sha2-backend` feature). See [what has to be trusted](./verification/README.md#what-has-to-be-trusted).

## Further Reading

- [Formal verification](./verification/README.md): theorem inventory, how to read the statements, trusted base, pinned versions
- [Architecture](./docs/architecture.md): crate graph, data flow, design rationale
- [Technical design](./docs/technical-design.md): traits, and the encoding, decoding and Merkleization algorithms
- [SSZ spec summary](./docs/ssz-spec-summary.md): short reference of the implemented spec
- [Releasing](./RELEASE.md): how a version is tested, tagged and published
- [Contributing](./CONTRIBUTING.md): setup, code style, pull requests

## License

Dual-licensed under [Apache-2.0](./LICENSE-APACHE) or [MIT](./LICENSE-MIT), at your option.
