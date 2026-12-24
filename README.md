# libssz

A fast, formally verified, `no_std`-first [Simple Serialize (SSZ)](https://ethereum.github.io/consensus-specs/ssz/simple-serialize) library for Ethereum consensus and zkVMs written in Rust.

[![crates.io](https://img.shields.io/crates/v/libssz.svg)](https://crates.io/crates/libssz)
[![docs.rs](https://img.shields.io/docsrs/libssz)](https://docs.rs/libssz)
[![Lean 4 Proofs](https://img.shields.io/badge/lean%204-1126%20theorems-2ea44f)](./verification/README.md)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/license-MIT%20%2F%20Apache--2.0-blue)](./LICENSE-MIT)

[Performance](#1-fast-codec--simd-merkleization) · [Formal Verification](#2-formally-verified-in-lean-4-against-ethlib) · [zkVM & no_std](#3-no_std--pluggable-zkvm-sha-256) · [SSZ & Progressive Types](#4-full-ssz--eip-74957916-progressive-types) · [Testing & Fuzzing](#5-spec-tests-property-tests--differential-fuzzing) · [Crate Layout](#6-modular-crates--zero-unsafe-codec) · [Getting Started](#getting-started) · [Scope & Comparison](#scope--comparison)

---

## What makes libssz different?

Most SSZ libraries force a trade-off between `no_std`/zkVM portability, SIMD-accelerated Merkleization, and formal correctness guarantees as consensus specs evolve. **libssz** brings six properties into four focused Rust crates:

1. **Fast codec & SIMD Merkleization** — **1.5×–8.6× faster** than Lighthouse (`ethereum_ssz`) on `BeaconState` encode/decode at 100K–1M validators and **3.7×–15× faster** on `Vec<u64>`, alongside SHA-256 Merkle kernels for x86-64 (4-way SHA-NI, 8-way AVX2, 16-way AVX-512) and AArch64 (4-way NEON).
2. **Formally verified in Lean 4** — **1,126 theorems** (zero `sorry`, standard axioms only, checked in CI on changes under `crates/` or `verification/`) prove the codec, collections, derived containers (`hash_tree_root` only for phase0 `BeaconBlock`/`BeaconState`), and the SHA-NI, AVX2, AVX-512, and NEON SHA-256 kernels equivalent to Ethereum's [EthLib](https://github.com/ethereum/EthLib) specification via Charon + Aeneas.
3. **`no_std + alloc` & pluggable zkVM SHA-256** — Verified on every commit for `thumbv7m-none-eabi` and `riscv64imac-unknown-none-elf`, with a zero-overhead `Sha256Hasher` trait for zkVM SHA-256 precompiles.
4. **Full SSZ through Heze** — Supports primitives, bounded collections, containers, unions, optional `ethereum-types`, and **EIP-7495 / EIP-7916** progressive containers, lists, and bitlists.
5. **Layered conformance & fuzzing** — Validated against **63,385 official Ethereum consensus spec test cases** across all 9 forks (`phase0` through `heze`), `ephyra` property tests, and **19 nightly libFuzzer targets** (4 of them differential against Lighthouse and `ssz_rs`).
6. **Clean crate layout & minimal `unsafe`** — Zero `unsafe` in the codec, collections, or derive macros; only 10 `unsafe` blocks in `libssz-merkle`: 8 CPU-feature-gated kernel calls, and the 16-byte load and store that the AVX2 and AVX-512 kernels use.

---

## 1. Fast Codec & SIMD Merkleization

SSZ sits on the hot path of consensus state transitions, P2P decoding, and zkVM block proving. `libssz` removes intermediate buffers and per-element overhead without sacrificing readability:

- **Direct-write containers & zero-overhead fixed structs:** Variable-size containers write variable fields directly to the output buffer and patch fixed offsets in place (`ContainerEncoder`), avoiding a second pass. All-fixed containers bypass `ContainerEncoder` entirely with direct field-by-field code from `libssz-derive`.
- **Bulk slice encode/decode without `unsafe`:** Little-endian `[u8; N]` arrays, integers, and fixed-size derived containers encode and decode in bulk via inlined slice overrides (`ssz_append_fixed_slice`, `ssz_decode_fixed_vec`).
- **SIMD SHA-256 kernels:** With `std`, `Sha2Hasher` dispatches at runtime to dedicated kernels that hash several Merkle pairs at once: on x86-64, up to four with SHA-NI, sixteen with AVX-512, and eight with AVX2 (on CPUs with neither); on little-endian AArch64, up to four with `FEAT_SHA256`. They use a precomputed padding schedule — while virtual zero-hash subtrees (`ZERO_HASHES`) avoid hashing empty regions.
- **Measured against Lighthouse & `ssz_rs`:** On Apple M3 Max and AMD Ryzen 9 9950X3D (`--release`, thin LTO), `libssz` beats Lighthouse (`ethereum_ssz` + `tree_hash`) on `BeaconState` encode/decode at 100K–1M validators (**1.5×–8.6×**) and `Vec<u64>` (**3.7×–15×**), and beats `ssz_rs` v0.9 by **19×–506×** on `BeaconState`. Where Lighthouse wins or ties: `BeaconState` encode at 16K validators on Apple M3 Max (`808 µs` vs `756 µs`), single `BeaconBlockHeader` decode on x86-64 (`0.8×`), and single-primitive decode / `hash_tree_root` (`~1×`). Note that the HTR rows below cover single-chunk primitives (no SHA-256 hashing); run `cargo bench --bench differential` (including `diff_htr_beacon_state`) to measure multi-chunk Merkleization.

<details>
<summary>Full benchmark tables (Apple M3 Max &amp; AMD Ryzen 9 9950X3D) — reproduce with <code>cargo bench --bench differential</code></summary>

Benchmarked against [Lighthouse](https://github.com/sigp/lighthouse) (`ethereum_ssz` + `tree_hash`) and [ssz_rs](https://github.com/ralexstokes/ssz-rs) v0.9, `--release` with thin LTO. *Note: in `benches/benches/differential.rs`, the `BeaconBlockHeader` baseline on the Lighthouse side uses hand-written field-by-field helpers rather than Lighthouse's derive macro.*

#### Apple M3 Max (ARM)

| Operation / Type | libssz | Lighthouse | ssz_rs | vs Lighthouse | vs ssz_rs |
| --- | --- | --- | --- | --- | --- |
| Encode `bool` | 214 ps | 3.9 ns | 29 ns | **18×** | **135×** |
| Encode `u64` | 235 ps | 4.0 ns | 29 ns | **17×** | **123×** |
| Encode `[u8; 32]` | 4.1 ns | 4.2 ns | 30 ns | ~1× | **7.3×** |
| Encode `BeaconBlockHeader` | 13.7 ns | 113 ns | 1.8 µs | **8.2×** | **131×** |
| Encode `Vec<u64>` (1K / 100K) | 118 ns / 10.4 µs | 433 ns / 56 µs | 14 µs / 1.5 ms | **3.7× / 5.4×** | **119× / 144×** |
| Decode `bool` | 430 ps | 430 ps | 432 ps | ~1× | ~1× |
| Decode `u64` | 461 ps | 461 ps | 480 ps | ~1× | ~1× |
| Decode `[u8; 32]` | 4.1 ns | 3.8 ns | 66 ns | ~1× | **16×** |
| Decode `BeaconBlockHeader` | 12.7 ns | 12.3 ns | 207 ns | ~1× | **16×** |
| Decode `Vec<u64>` (1K / 100K) | 123 ns / 10.3 µs | 1.23 µs / 154 µs | 780 ns / 112 µs | **10× / 15×** | **6.3× / 10.9×** |
| Encode `BeaconState` (16K / 100K / 300K / 1M) | 808 µs / 654 µs / 11.9 ms / 5.67 ms | 756 µs / 5.61 ms / 18.0 ms / 19.0 ms | 75.1 ms / 215 ms / 551 ms / 1.73 s | 0.94× / **8.6×** / **1.5×** / **3.4×** | **93× / 329× / 46× / 305×** |
| Decode `BeaconState` (16K / 100K / 300K / 1M) | 123 µs / 539 µs / 1.51 ms / 4.94 ms | 237 µs / 804 µs / 2.23 ms / 7.22 ms | 9.16 ms / 28.4 ms / 76.1 ms / 230 ms | **1.9× / 1.5× / 1.5× / 1.5×** | **74× / 53× / 50× / 47×** |
| HTR `bool` / `u64` / `[u8; 32]` (1 chunk, no SHA-256) | 3.1 ns / 3.1 ns / 3.6 ns | 3.2 ns / 3.2 ns / 3.6 ns | 3.2 ns / 48.6 ns / 88.3 ns | ~1× | ~1× / **15.7×** / **24.5×** |

#### AMD Ryzen 9 9950X3D (x86-64)

| Operation / Type | libssz | Lighthouse | ssz_rs | vs Lighthouse | vs ssz_rs |
| --- | --- | --- | --- | --- | --- |
| Encode `u64` / `[u8; 32]` | 3.39 ns / 3.47 ns | 11.0 ns / 11.1 ns | 11.1 ns / 539 ns | **3.2× / 3.2×** | **3.3× / 155×** |
| Encode `BeaconBlockHeader` | 10.1 ns | 84.2 ns | 1.71 µs | **8.4×** | **170×** |
| Encode `Vec<u64>` (1K / 100K) | 58.6 ns / 9.20 µs | 400 ns / 35.8 µs | 23.9 µs / 2.36 ms | **6.8× / 3.9×** | **407× / 257×** |
| Decode `u64` / `[u8; 32]` | 315 ps / 3.2 ns | 317 ps / 3.4 ns | 317 ps / 72 ns | ~1× | ~1× / **23×** |
| Decode `BeaconBlockHeader` | 8.96 ns | 7.08 ns | 196 ns | 0.8× | **22×** |
| Decode `Vec<u64>` (1K / 100K) | 55.7 ns / 9.24 µs | 843 ns / 59.7 µs | 591 ns / 31.8 µs | **15× / 6.5×** | **11× / 3.4×** |
| Encode `BeaconState` (16K / 100K / 300K / 1M) | 148 µs / 450 µs / 3.22 ms / 10.1 ms | 160 µs / 773 µs / 6.21 ms / 20.3 ms | 74.9 ms / 201 ms / 513 ms / 1.58 s | ~1× / **1.7×** / **1.9×** / **2.0×** | **506× / 446× / 159× / 156×** |
| Decode `BeaconState` (16K / 100K / 300K / 1M) | 72.5 µs / 313 µs / 2.74 ms / 9.27 ms | 185 µs / 908 µs / 4.18 ms / 13.9 ms | 6.83 ms / 20.5 ms / 55.2 ms / 172 ms | **2.6× / 2.9× / 1.5× / 1.5×** | **94× / 66× / 20× / 19×** |
| HTR `bool` / `u64` / `[u8; 32]` (1 chunk, no SHA-256) | 2.24 ns / 2.36 ns / 2.79 ns | 2.20 ns / 2.10 ns / 2.79 ns | 2.30 ns / 33.0 ns / 57.8 ns | ~1× | ~1× / **14×** / **21×** |

</details>

---

## 2. Formally Verified in Lean 4 against EthLib

A fast SSZ implementation is dangerous if a subtle offset or bitlist bug lets two clients disagree on validity or state roots. `verification/` translates the Rust crates to Lean 4 via [Charon + Aeneas](https://github.com/AeneasVerif/aeneas) and proves equivalence against Ethereum's [EthLib](https://github.com/ethereum/EthLib) specification:

- **1,126 checked theorems, zero `sorry`:** Covers primitives, fixed and variable lists/vectors, `SszList`, `SszVector`, bitfields, `ProgressiveList` / `ProgressiveBitlist` (EIP-7916), progressive containers (EIP-7495 — codec and root for `ExecutionPayloadBid`, roots for the other example progressive containers), `ethereum_types`, derived consensus containers (`Validator`, `Attestation`, `ExecutionPayload`, and `hash_tree_root` only for phase0 `BeaconBlock` and `BeaconState`), Merkleization (`merkleize`, `pack`, `mix_in_length`, `mix_in_active_fields`), the **x86-64 SHA-NI, AVX2, and AVX-512** kernels with the choice between them for every combination of CPU features, and the **AArch64 NEON** kernel. On changes under `crates/` or `verification/`, CI runs `make -C verification proofs` and enforces the exact theorem inventory and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Kraken x64 semantics cross-check:** Six of the eight hand-written instruction models of the SHA-NI kernel (`Intrinsics.lean`) are proven equal on every input to [Kraken](https://github.com/AeneasVerif/kraken)'s independent x64 assembly semantics (14 theorems, avoiding `bv_decide` and `native_decide`). The 29 AVX2 and AVX-512 models are outside this cross-check; `difftest-merkle/` tests them.
- **Dual differential testing:** `difftest/` checks the Rust crates against the Lean model, EthLib, and the pre-verification baseline; `difftest-merkle/` checks the CPU's real SHA/SIMD instructions against the Lean instruction models (29,730 x86-64 cases, with 17/17 bugs planted in the SHA-NI models and 6/6 in the AVX2 and AVX-512 models caught; 3,891 AArch64 cases on Apple M4 Max with 0 mismatches).
- **Proven divergences & trusted base:** Formal proofs also document exact boundaries where `libssz` diverges from EthLib — decoding or encoding inputs of 4 GiB or more (where `as u32` offsets truncate on encode and total size is not capped at 2³² on decode) and progressive bitlists past `usize::MAX` bits. See [`verification/README.md`](./verification/README.md) for the full trusted computing base and out-of-scope items.

---

## 3. `no_std` & Pluggable zkVM SHA-256

Running SSZ inside a zkVM guest or embedded target means no `std`, tight cycle budgets, and custom SHA-256 precompiles:

- **Verified `no_std + alloc` targets:** Every commit checks `libssz`, `libssz-types`, and `libssz-merkle` with `--no-default-features --features alloc` against both **`thumbv7m-none-eabi`** (ARM Cortex-M) and **`riscv64imac-unknown-none-elf`** (RISC-V zkVMs).
- **Zero-cost pluggable hasher:** Implement the one required method (`fn hash(&self, data: &[u8]) -> [u8; 32]`) of `Sha256Hasher` (four methods total — override `hash_layer_in_place` as the main batched path, along with `hash_layer` and `hash_pair`, for batched precompiles). Disabling default features removes `sha2` from runtime dependencies (`sha2` remains a build-time dependency for generating `ZERO_HASHES`) so Merkleization routes straight through your zkVM's SHA-256 accelerator.

```rust
#![no_std]
extern crate alloc;

use libssz_merkle::{HashTreeRoot, Sha256Hasher};

struct ZkSha256;

impl Sha256Hasher for ZkSha256 {
    fn hash(&self, data: &[u8]) -> [u8; 32] {
        // Call your zkVM's SHA-256 precompile here (e.g. SP1, RISC Zero, ZisK, OpenVM)
        zkvm_sha256(data)
    }
}

fn root_of_pubkey(pubkey: &[u8; 48]) -> [u8; 32] {
    // 48 bytes span two 32-byte chunks, exercising ZkSha256::hash
    pubkey.hash_tree_root(&ZkSha256)
}
```

---

## 4. Full SSZ & EIP-7495/7916 Progressive Types

`libssz` implements the core SSZ specification alongside newer Ethereum consensus extensions:

- **Primitives & byte vectors:** `bool`, `u8`..`u128`, `[u8; N]`, plus optional `ethereum-types` (`H32`..`H520`, `U64`..`U512`) behind the `ethereum_types` feature.
- **Bounded & progressive collections (`libssz-types`):** `SszVector<T, N>`, `SszList<T, N>`, `SszBitvector<N>`, `SszBitlist<N>`, plus **EIP-7916** `ProgressiveList<T>` and `ProgressiveBitlist`.
- **Derive macros (`libssz-derive`):** `#[derive(SszEncode, SszDecode, HashTreeRoot)]` for structs, `#[ssz(transparent)]` newtypes, `#[ssz(enum_behaviour = "union")]` unions, and **EIP-7495** progressive containers with explicit `active_fields` bitmasks for deprecated fields.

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

let header = BeaconBlockHeader {
    slot: 1,
    proposer_index: 0,
    parent_root: [0u8; 32],
    state_root: [0u8; 32],
    body_root: [0u8; 32],
};
let bytes = header.to_ssz();
let decoded = BeaconBlockHeader::from_ssz_bytes(&bytes).unwrap();
let root = decoded.hash_tree_root(&Sha2Hasher);
```

---

## 5. Spec Tests, Property Tests & Differential Fuzzing

- **63,385 official consensus spec vectors:** Validated against `ethereum/consensus-specs` (`v1.7.0-alpha.13`) covering `ssz_generic` (including EIP-7916 progressive collections, EIP-7495 progressive containers, and compatible unions) plus `ssz_static` across all **9 forks** (`phase0` through `heze`) in both `mainnet` and `minimal` presets — checking decode, re-encode roundtrip, and `hash_tree_root`.
- **Property-based testing (`ephyra` on stable Rust):** `property-tests/` runs as part of `make test`, verifying canonical decoding under byte edits, equivalence with an independent naive `sha2` reference model, collection state-machine invariants against `Vec`, and 3-way differential decoding against Lighthouse and `ssz_rs` (when `ssz_rs` 0.9.0 alone disagrees on validity, the case is counted in the report rather than failed) with shrinking counterexamples and LLVM coverage-gap reports.
- **19 nightly libFuzzer targets:** `fuzz/` runs 19 nightly targets covering adversarial offsets, deep nesting, wide unions, variable containers, and construction APIs — **4 of them differential** against Lighthouse and `ssz_rs` (`diff_encode`, `diff_decode`, `diff_hash_tree_root`, `diff_htr_container`) — complemented by deterministic `iai-callgrind` instruction-count benchmarks in CI.

---

## 6. Modular Crates & Zero-`unsafe` Codec

The workspace splits into four small crates (`libssz-types` → `libssz-merkle` → `libssz`; `libssz-derive` is a proc-macro crate generating code against `libssz` and `libssz-merkle`):

| Crate | Role | `unsafe` in production code |
| --- | --- | --- |
| [`libssz`](./crates/ssz) | `SszEncode` / `SszDecode` traits, primitives, container codecs | `0` |
| [`libssz-types`](./crates/ssz-types) | `SszVector`, `SszList`, `SszBitvector`, `SszBitlist`, `ProgressiveList`, `ProgressiveBitlist` | `0` |
| [`libssz-merkle`](./crates/ssz-merkle) | `HashTreeRoot`, `Sha256Hasher`, `merkleize`, `merkleize_progressive`, SHA-NI, AVX2, AVX-512 & NEON kernels | `10`: 8 runtime-dispatched kernel calls, 2 memory accesses (`x86.rs`) |
| [`libssz-derive`](./crates/ssz-derive) | `#[derive(SszEncode, SszDecode, HashTreeRoot)]` | `0` |

---

## Getting Started

### Add dependencies

```bash
# Standard (std + SIMD SHA-256)
cargo add libssz libssz-derive libssz-merkle libssz-types

# no_std + alloc (zkVMs, WASM, embedded; add sha2-backend on libssz-merkle if you want Sha2Hasher)
cargo add libssz --no-default-features --features alloc
cargo add libssz-types --no-default-features --features alloc
cargo add libssz-merkle --no-default-features --features alloc
cargo add libssz-derive
```

### Bounded collections

```rust
use libssz_types::{SszBitlist, SszBitvector, SszList, SszVector};

let v = SszVector::<u64, 4>::try_from(vec![1, 2, 3, 4]).unwrap();
let mut l = SszList::<u64, 1024>::default();
l.push(42).unwrap();

let bv = SszBitvector::<8>::default();
let mut bl = SszBitlist::<64>::default();
bl.push(true).unwrap();
```

### Run tests, benchmarks & formal proofs

```bash
make test                    # unit, integration & ephyra property tests
make test-alloc              # no_std + alloc test suite
make spec-tests              # 63,385 official consensus spec test cases (~1.25 GB download)
make bench                   # criterion benchmarks (vs Lighthouse & ssz_rs)
make -C verification proofs  # check all 1,126 Lean 4 theorems (requires elan + lake cache)
```

Run `make help` for `fuzz-quick`, `property-tests-long`, `property-tests-coverage`, `no-std-check`, and `ci`.

---

## Scope & Comparison

| Dimension | libssz | Lighthouse (`ethereum_ssz` + `tree_hash`) | `ssz_rs` (v0.9) |
| --- | --- | --- | --- |
| **`no_std + alloc` & RISC-V zkVMs** | Built in from day one; CI checks ARM & RISC-V targets + pluggable `Sha256Hasher` | `std`-oriented | `no_std` support available; slower codec & HTR |
| **Formal verification** | 1,126 Lean 4 theorems vs. EthLib (codec, types, SHA-NI, AVX2, AVX-512 & NEON kernels) + Kraken x64 cross-check | Spec tests & fuzzing; no Lean proof suite | Spec tests; no Lean proof suite |
| **EIP-7495 / EIP-7916 progressive types** | Supported (`ProgressiveList`, `ProgressiveBitlist`, `progressive_container`); proven for collections, `ExecutionPayloadBid` codec/root, and example container roots | Not benchmarked here | Not implemented in v0.9 |
| **Codec & `BeaconState` speed** | 1.5×–8.6× faster than Lighthouse on 100K–1M `BeaconState`; 3.7×–15× on `Vec<u64>` | Faster on 16K M3 `BeaconState` encode (`756 µs` vs `808 µs`) & x86-64 `BeaconBlockHeader` decode (`0.8×`) | 19×–506× slower on `BeaconState` |
| **Production mileage & ecosystem breadth** | Newer library (`v0.3.0`); focuses on core SSZ + Merkleization | **Multi-year Mainnet production track record across Lighthouse and downstream Rust tooling** | Established API used across several Rust Ethereum projects |

**Known limits & scope notes:**
- **4 GiB boundary:** Encoding values of 4 GiB or more truncates offsets (`as u32`), and decoding does not reject total lengths of 2³² bytes or more (formally documented in [`verification/README.md`](./verification/README.md#divergences-from-the-specification-proven)).
- **Proof & CI scope:** Container proofs verify the code `libssz-derive` generates for `verif_example.rs`, not the proc-macro engine itself. Phase0 `BeaconBlock` and `BeaconState` prove `hash_tree_root` only (their codecs are out of scope); `ExecutionPayloadBid` is the only progressive container with a proven codec; unions and zero-length vectors are outside the proof suite ([`verification/README.md`](./verification/README.md#out-of-scope)). The Lean CI workflow runs on changes under `crates/` or `verification/`: it checks the proofs against the committed Aeneas model, extracts the Rust code again to check that the model is current, and runs the x86-64 tests of `difftest-merkle/` on an emulated CPU (Intel SDE). The full `difftest` and `kraken-crosscheck` are run manually via `make -C verification`.
- **Hasher & hardware kernels:** `Sha2Hasher` requires the `sha2-backend` feature (enabled by default via `std`; in `no_std + alloc`, enable `--features alloc,sha2-backend` or implement `Sha256Hasher` directly). Outside x86-64 with SHA-NI, AVX2, or AVX-512 (F and BW) and little-endian AArch64 with `FEAT_SHA256` (or without `std`), `Sha2Hasher` falls back to the `sha2` crate, which also hashes single pairs on x86-64 CPUs without SHA-NI.

---

## Documentation

- [Formal Verification (`libssz ≡ EthLib`)](./verification/README.md) — theorem inventory, trusted computing base, Kraken cross-check, and difftests
- [Architecture](./docs/architecture.md) — crate layout, dependency graph, and design rationale
- [Technical Design](./docs/technical-design.md) — trait design and encoding/decoding algorithms
- [SSZ Spec Summary](./docs/ssz-spec-summary.md) — concise reference of the implemented spec
- [Releasing](./RELEASE.md) — how a version is tested, tagged, and published

## Contributing

We welcome contributions! See [CONTRIBUTING.md](./CONTRIBUTING.md) for setup and PR guidelines.

## License

Dual-licensed under [Apache-2.0](./LICENSE-APACHE) or [MIT](./LICENSE-MIT), at your option.
