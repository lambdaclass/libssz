# Verification: libssz ≡ EthLib

Lean 4 proofs that libssz's SSZ codec and Merkleization compute what the
[EthLib](https://github.com/ethereum/EthLib) specification says. The Rust code is translated to
Lean by [Charon + Aeneas](https://github.com/AeneasVerif/aeneas); the proofs are about that
translation, and EthLib's own definitions are the specification.

## What is proven

Every theorem has the form `f x ⦃ r => P r ⦄`: the Rust function `f`, as translated by Aeneas,
terminates without panicking and its result `r` satisfies `P`. `P` compares `r` with EthLib's
`serialize`, `deserialize`, `hashTreeRoot` or `combine` (SHA-256 of two nodes).

| What | Main theorems | Where |
|---|---|---|
| `bool`, `u8`…`u128`: encode and decode | `U64.ssz_append.spec`, `U64.from_ssz_bytes.spec`, … | `Libssz/Proofs/Bool.lean`, `Uint.lean` |
| lists of fixed-size items (integers, `bool`, `[u8; N]`) | `U64.decode_list.spec`, `U64.encode_list.spec`, … | `Libssz/Proofs/Lists.lean` |
| lists of variable-size items, generic in the item | `decode_var_list.spec`, `encode_var_list.agrees` | `Libssz/Proofs/VarLists.lean`, `VarEncode.lean` |
| vectors of fixed-size or variable-size items, generic in the item | `decode_fixed_vector.spec`, `decode_var_vector.spec`, and their `overflow_spec` | `Libssz/Proofs/Vectors.lean` |
| containers, on the code `#[derive]` generates | `Example.from_ssz_bytes.spec`, `Example.encode.agrees` | `Libssz/Proofs/Container.lean` |
| fixed-size consensus containers (`Checkpoint`, `Fork`, `Validator`, …) | `Validator.from_ssz_bytes.spec`, … | `Libssz/Proofs/FixedContainers.lean` |
| the trait defaults of `ssz_append_fixed_slice`, `ssz_fixed_slice_to_vec`, `ssz_write_fixed` and `ssz_decode_fixed_vec`, generic in the item; lists of fixed-size items that keep the default decode | `decode_fixed_list_default.spec`, `ssz_append_fixed_slice.default.spec`, `Bool.ssz_fixed_slice_to_vec.spec`, … | `Libssz/Proofs/Defaults.lean` |
| `ethereum_types`: the hashes `H32`…`H520` as `byteVector n`, `U64`…`U256` as `uint64`…`uint256`, and `U512` as `byteVector 64`: encode and decode of single values, in-place encode (`ssz_write_fixed`, the trait default for the integers), encode of slices (`ssz_append_fixed_slice`), decode of lists and vectors (the default `ssz_decode_fixed_vec`), and `to_ssz` of single values and of `Vec`s | `EthH256.ssz_append.spec`, `EthU256.from_ssz_bytes.spec`, `EthU256.ssz_write_fixed.spec`, `uint_write_fixed.spec`, `EthH256.ssz_append_fixed_slice.spec`, `EthU256.decode_list.spec`, `EthU256.decode_vector.spec`, `EthH256.to_ssz.spec`, `EthU256.vec_to_ssz.spec`, … | `Libssz/Proofs/EthTypes.lean` |
| the SHA-NI kernel (x86-64) computes `combine` | `hash_pair.spec`, `hash_one.spec`, `hash_pairs_x2.spec`, `hash_pairs_x3.spec`, `hash_pairs_x4.spec`, `hash_layer.spec` | `Libssz/Merkle/Proofs/Kernel.lean` |
| the AVX2 and AVX-512 kernels compute `combine` in every lane, also in a group that is not full | `Avx2.hash_pairs.spec`, `Avx2.hash_layer.spec`, `Avx512.hash_pairs.spec`, `Avx512.hash_layer.spec` | `Libssz/Merkle/Proofs/Avx2.lean`, `Avx512.lean` |
| the choice between them gives the layer of the specification, whatever features the CPU has | `x86_hash_layer.spec`, `cpu_lawful` | `Libssz/Merkle/Proofs/Dispatch.lean` |
| the same kernel for AArch64 | the same names | `Libssz/MerkleNeon/Proofs/Kernel.lean` |
| the tree: `merkleize`, `pack`, `mix_in_length`, progressive | `merkleize.spec`, `pack.spec`, `mix_in_length.spec`, … | `Libssz/Merkle/Proofs/Tree.lean`, `Pack.lean`, `Zero.lean` |
| `mix_in_active_fields` (EIP-7495): the root with the `active_fields` node mixed in, and the panic on an illegal configuration | `mix_in_active_fields.spec`, `mix_in_active_fields.panics_of_long`, `mix_in_active_fields.fails_of_last` | `Libssz/Merkle/Proofs/ActiveFields.lean` |
| `hash_tree_root` of basic types, `[u8; N]`, `Vec<T>`, containers | `Validator.hash_tree_root.spec`, `VecU64.hash_tree_root.spec`, … | `Libssz/Merkle/Proofs/Types.lean`, `Vecs.lean`, `Composite.lean` |
| `ethereum_types`: `hash_tree_root` and `is_basic_type` of the hashes `H32`…`H520` as `byteVector n`, `U64`…`U256` as `uint64`…`uint256`, and `U512` as `byteVector 64`; `Vec` of the hashes and of `U512`, and of `U64`…`U256`, which are packed | `EthH256.hash_tree_root.spec`, `EthU256.hash_tree_root.spec`, `EthU512.hash_tree_root.spec`, `EthU256.is_basic_type_eq`, `VecEthH256.hash_tree_root.spec`, `VecEthU256.hash_tree_root.spec`, … | `Libssz/Merkle/Proofs/EthTypes.lean` |
| `SszList`, `SszVector`, bitfields, `BeaconBlock`, `BeaconState` (phase0) | `SszListU64.hash_tree_root.spec`, `BeaconState.hash_tree_root.spec`, … | `Libssz/SszTypes/Proofs/` |
| `SszList` and `SszVector`: decode generic in the item; encode of `u8`, `u64` and `[u8; M]` items | `SszList.from_ssz_bytes.spec`, `SszVector.from_ssz_bytes.spec`, `SszVectorU64.ssz_append.spec`, … | `Libssz/SszTypes/Proofs/Codec.lean` |
| `ProgressiveList` (EIP-7916), without a limit: decode generic in the item; encode of `u8`, `u64` and `[u8; M]` items; `hash_tree_root` of `bool` and `u8`…`u128` items, and generic in composite items | `ProgressiveList.from_ssz_bytes.spec`, `ProgressiveListU64.hash_tree_root.spec`, `ProgressiveList.composite_root`, … | `Libssz/SszTypes/Proofs/Progressive.lean` |
| `ProgressiveBitlist` (EIP-7916): encode, decode and `hash_tree_root` | `ProgressiveBitlist.from_ssz_bytes.spec`, `ProgressiveBitlist.ssz_append.spec`, `ProgressiveBitlist.hash_tree_root.spec` | `Libssz/SszTypes/Proofs/ProgressiveBits.lean` |
| progressive containers (EIP-7495), on the code `#[derive]` generates: one field, gaps, and `ExecutionPayloadBid` (heze) | `ExecutionPayloadBid.hash_tree_root.spec`, `ProgressiveSingleList.hash_tree_root.spec`, … | `Libssz/SszTypes/Proofs/ProgressiveContainers.lean` |
| `ExecutionPayloadBid` (heze) encode and decode: a progressive container encodes as a container (EIP-7495) | `ExecutionPayloadBid.encode.agrees`, `ExecutionPayloadBid.from_ssz_bytes.spec`, … | `Libssz/SszTypes/Proofs/BidCodec.lean` |
| `ExecutionPayload` (capella) encode and decode, with lists of byte lists and of `Withdrawal`; encode of a `Vec` of any fixed-size item, given the encode of a slice of items | `ExecutionPayload.encode.agrees`, `ExecutionPayload.from_ssz_bytes.spec`, `encode_fixed_list.spec`, … | `Libssz/SszTypes/Proofs/PayloadCodec.lean` |
| decode of the attestation and deposit containers (phase0): `DepositData`, `Deposit`, `IndexedAttestation`, `Attestation`, `PendingAttestation`, `AttesterSlashing` | `IndexedAttestation.from_ssz_bytes.spec`, `AttesterSlashing.from_ssz_bytes.spec`, … | `Libssz/SszTypes/Proofs/AttDecode.lean` |
| `SszList`, `SszVector` and `ProgressiveList` encode of `bool`, `u16`, `u32`, `u128` and of any fixed-size item (`Withdrawal`); `SszList` and `SszVector` `hash_tree_root` of `bool` to `u128`; `Vec<T>` `hash_tree_root` of `bool` and `u8` to `u128` | `SszListU16.ssz_append.spec`, `SszList.ssz_append_fixed.spec`, `SszVectorBool.hash_tree_root.spec`, `VecU128.hash_tree_root.spec`, … | `Libssz/SszTypes/Proofs/Instances.lean` |
| encode of `IndexedAttestation`, `Attestation`, `PendingAttestation`, `AttesterSlashing`, `DepositData` and `Deposit` (phase0); `SszVector` of any item written in place | `Attestation.encode.agrees`, `Deposit.encode.agrees`, `SszVector.write_spec`, … | `Libssz/SszTypes/Proofs/AttCodec.lean` |
| the `ssz_append_fixed_slice` that `ssz-derive` writes, generic in the container, from the item's `ssz_write_fixed`; for `Checkpoint`, `Fork`, `BeaconBlockHeader`, `Validator` and `AttestationData` of the codec | `derived_append_fixed_slice.spec`, `Validator.ssz_append_fixed_slice.spec`, … | `Libssz/Proofs/DerivedSlice.lean` |
| `SszList`, `SszVector` and `ProgressiveList` encode of the fixed-size containers (`Checkpoint`, `Fork`, `BeaconBlockHeader` and `Validator` of the codec, `AttestationData` of the codec and of the tree, `DepositData`, `Withdrawal`) and of the `ethereum_types`; decode and `hash_tree_root` of the `ethereum_types` in them, packed for `U64`…`U256` | `SszListValidator.ssz_append.spec`, `SszVectorEthH256.from_ssz_bytes.spec`, `ProgressiveListEthU256.hash_tree_root.spec`, `SszList.limbs_root`, … | `Libssz/SszTypes/Proofs/FixedItems.lean` |
| encode of the other derived fixed-size containers: `Checkpoint`, `Fork`, `BeaconBlockHeader` and `Validator` of the tree, `Eth1Data`, `VoluntaryExit`, `SignedVoluntaryExit`, `SignedBeaconBlockHeader` and `ProposerSlashing`; their `ssz_append_fixed_slice`, and `SszList`, `SszVector` and `ProgressiveList` encode of them | `mValidator.encode.agrees`, `ProposerSlashing.encode.agrees`, `Eth1Data.ssz_append_fixed_slice.spec`, `SszListMerkleValidator.ssz_append.spec`, `SszListEth1Data.ssz_append.spec`, … | `Libssz/SszTypes/Proofs/DerivedEncode.lean` |
| the `ssz_decode_fixed_vec` that `ssz-derive` writes, generic in the container, from one turn of its loop (`DecodeStep`); the decode of a list of any fixed-size item, given that method | `derived_decode_fixed_vec.spec`, `decode_fixed_list.spec`, … | `Libssz/Proofs/DerivedDecode.lean` |
| `SszList`, `SszVector` and `ProgressiveList` decode of the derived fixed-size containers except `Deposit`: `Checkpoint`, `Fork`, `BeaconBlockHeader`, `Validator` and `AttestationData` of the codec, `Checkpoint` and `AttestationData` of the tree, `DepositData`, `Withdrawal` | `Validator.decode_step`, `SszListValidator.from_ssz_bytes.spec`, `SszVectorWithdrawal.from_ssz_bytes.spec`, `ProgressiveListMerkleAttestationData.from_ssz_bytes.spec`, … | `Libssz/SszTypes/Proofs/DerivedLists.lean` |
| `SszList`, `SszVector` and `ProgressiveList` `hash_tree_root` of the derived containers: `Checkpoint`, `Fork`, `BeaconBlockHeader`, `Validator` and `AttestationData` of the tree, `Eth1Data`, `VoluntaryExit`, `SignedVoluntaryExit`, `SignedBeaconBlockHeader`, `ProposerSlashing`, `IndexedAttestation`, `AttesterSlashing`, `Attestation`, `PendingAttestation`, `DepositData`, `Withdrawal`; the rows of those that had none | `mCheckpoint.rows`, `SszVectorEth1Data.hash_tree_root.spec`, `ProgressiveListAttestation.hash_tree_root.spec`, … | `Libssz/SszTypes/Proofs/DerivedRoots.lean` |
| constructors and mutators of `SszList`, `SszVector` and the bitfields keep their invariants (at most `N` items, exactly `N`, canonical bytes), and `get`, `set`, `push` and `count_ones` read, change, append and count bits; `ProgressiveBitlist::push` panics at `usize::MAX` bits | `SszBitlist.push.spec`, `ProgressiveBitlist.push.fails_of_max`, `SszBitlist.set.spec`, `SszBitlist.count_ones.spec`, `SszList.push.spec_ok`, … | `Libssz/SszTypes/Proofs/Invariants.lean` |

`Axioms.lean` lists the main theorems (1126) and prints their axioms: only Lean's standard ones
(`propext`, `Classical.choice`, `Quot.sound`), no `sorry`. `make proofs` runs it and fails if
any theorem is missing, replaced, repeated or uses another axiom (`scripts/check_axioms.py`).

How to read the statements:

* `bytes` (`Libssz/Proofs/Bytes.lean`) maps an Aeneas `Vec<u8>` or slice to EthLib's `Bytes`.
* `Agrees toV r spec` (`Libssz/Proofs/Bridge.lean`) holds when Rust and EthLib both accept
  with the same value, or both reject with corresponding errors (`ErrMatch`, for example
  `InvalidFixedLength { expected, got }` ↔ `.scope expected got`). Any other combination is
  `False`, so "both fail" is not enough: they must fail for the same reason, and most cases
  also require the same data. Three cases pair errors by the faulty part of the input instead:
  * `ErrMatch.offsetTable` pairs any offset-table failure of libssz (`OffsetOutOfBounds`,
    `OffsetsAreNotMonotonicallyIncreasing`) with any of EthLib (`.offsetPastScope`,
    `.offsetUnordered`), not the identical reason or data. A table with competing faults can
    get different reasons: for an out-of-bounds offset followed by a smaller one, libssz
    reports `OffsetOutOfBounds` at the first, and EthLib reports `.offsetUnordered`;
  * `ErrMatch.firstOffset` pairs an invalid first offset with `.offsetBelowTable` or
    `.offsetUnaligned`, which the two sides check in a different order;
  * `ErrMatch.noDelimiter` pairs `MissingDelimiterBit` with EthLib's three bitlist errors
    (`.emptyEncoding`, `.noDelimiter`, `.trailingZeros`).
* Decode statements hold for every input under 4 GiB, except the bitlists, which have their own
  condition and no size bound: for `SszBitlist`, `8 ×` the length must fit in a `usize`; for
  `ProgressiveBitlist`, the bit count must fit in a `usize`. Encode statements say that EthLib
  accepts the value and libssz writes exactly its bytes.

The containers in `crates/*/src/verif_example.rs` (behind the `verif-example` feature, not part
of the API) exist for these proofs: Charon translates exactly the code that `#[derive]`
generates for them.

## Divergences from the specification, proven

* **Decode of inputs of 4 GiB or more.** EthLib rejects every byte list, byte vector, list,
  progressive list, vector, container or progressive container input of 2³² bytes or more
  (`offsetOverflow`), even a list of fixed-size items, which has no offsets. libssz accepts it,
  in a list, a progressive list, a vector or a container with variable-size fields (proven for
  the example container), whose decoder checks each offset but not the total size.
  `U64.decode_list_diverges`, `ProgressiveListU64.decode_diverges`, `Example.decode_diverges`;
  `Example.decode_diverges_64` gives a 2³²-byte input that meets its premises on 64-bit targets
  (on 32-bit ones, no slice is that long).
* **Decode of a progressive bitlist of more than `usize::MAX` bits.** libssz accepts every bit
  count up to `usize::MAX`, and refuses a delimiter that gives `usize::MAX + 1` bits or more with
  `InvalidByteLength { expected: usize::MAX, got: usize::MAX }`; EthLib has no bound. That
  takes an input of at least `usize::MAX / 8 + 2` bytes (2⁶¹ + 1 on 64-bit).
  `ProgressiveBitlist.decode_diverges`.
* **Encode of values of 4 GiB or more.** Offsets are written with `as u32` and silently
  truncated, so `decode(encode(x)) ≠ x`; EthLib rejects the value. Proven for both places in
  the code: lists (`encode_var_list.diverges`) and containers (`Example.encode.diverges`).

## Layout

```
lean/
  Libssz/Code/                 Aeneas model of crates/ssz (the codec)
  Libssz/Merkle/Code/          Aeneas model of crates/ssz-merkle (x86-64: the kernels, tree)
  Libssz/MerkleNeon/Code/      Aeneas model of the AArch64 kernel (crates/ssz-merkle/src/neon.rs)
  Libssz/SszTypes/Code/        Aeneas model of crates/ssz-types
  Libssz/**/Proofs/            the proofs
  Libssz/StdModel.lean         hand-written models of nine core/alloc functions
  Libssz/EthTypesModel.lean    hand-written models of the ethereum-types functions libssz calls
  Libssz/Merkle/Intrinsics.lean, Libssz/Merkle/WideIntrinsics.lean,
  Libssz/MerkleNeon/Intrinsics.lean
                               hand-written models of the SHA/SIMD instructions
  Libssz/SszTypes/SmallVecModel.lean
                               hand-written model of SmallVec
  Axioms.lean                  the main theorems and their axioms
  DiffTest*.lean               executables that run the model and EthLib, for difftest/
scripts/                       post-processing of the Aeneas output, and proof generators
difftest/                      libssz vs libssz before the rewrite vs Lean model vs EthLib
difftest-merkle/               SHA kernels: CPU vs instruction models vs Aeneas model vs EthLib vs sha2
kraken-crosscheck/             the x86 instruction models vs Kraken's x64 semantics (a Lake
                               package of its own)
```

Pipeline:

```
crates/ssz         ──charon──▶ libssz.llbc              ──aeneas──▶ lean/Libssz/Code/
crates/ssz-merkle  ──charon──▶ libssz-merkle-shani.llbc ──aeneas──▶ lean/Libssz/Merkle/Code/
  (for aarch64)    ──charon──▶ libssz-merkle-neon.llbc  ──aeneas──▶ lean/Libssz/MerkleNeon/Code/
crates/ssz-types   ──charon──▶ libssz-types.llbc        ──aeneas──▶ lean/Libssz/SszTypes/Code/
                   (each FunsExternal.lean is completed by scripts/complete_externals_*.py;
                    scripts/resolve_loop_defaults.py resolves the loop defaults of ethereum_types)
                    the tree's LLBC is first rewritten by scripts/patch_active_fields.py)
```

## Running it

Lean comes through [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` pins the
version. The first time, in `lean/`:

```bash
lake update && lake exe cache get   # Aeneas, EthLib and Mathlib (with Mathlib's build cache)
```

Then, from `verification/`:

```bash
make proofs     # lake build + the axioms check (fails on `sorry` or any other axiom)
make difftest   # builds the Lean executables, then cargo test --release in both difftest crates
```

`make proofs` does not need Charon or Aeneas: the generated model is committed. To regenerate it
after changing the Rust code, install Charon and Aeneas at the versions below (Aeneas'
`make setup-charon` builds the matching Charon) and run:

```bash
make extract CHARON=/path/to/charon AENEAS=/path/to/aeneas
```

`git diff lean/` then shows how the model changed, and `make proofs` whether the proofs still
hold.

CI does this on every change to the Rust code (`scripts/check_extraction.py`), so the committed
model cannot fall behind.

The cross-check against Kraken is a separate target, because Kraken pins another Lean toolchain:

```bash
make kraken-crosscheck   # lake build in kraken-crosscheck/ + the axioms check
```

The first run downloads that toolchain and Kraken. It needs neither Mathlib nor Aeneas.

`make test-scripts` tests the axioms check itself, with Lean outputs that it must accept or
reject. It only needs Python.

`python3 -I scripts/planted_bugs.py` plants bugs in the kernels, in their model and in the
instruction models, one at a time, and fails if the tests or the proofs do not notice one. It
needs a CPU with SHA-NI, AVX2 and AVX-512, or Intel SDE. CI runs it every week.

## What has to be trusted

* **Lean:** the kernel of the version in `lean/lean-toolchain`, the three standard axioms, and
  Mathlib's `.olean` files from its build cache.
* **Rust to Lean:**
  * the rustc frontend Charon uses, Charon and Aeneas at the versions below;
  * the codec is extracted with the `verif-example` and `ethereum_types` features and no
    `--opaque`; Aeneas runs with
    `-filter-trait-methods` so unused `Iterator` methods are left out;
  * Merkleization is extracted starting from the x86-64 kernels (`shani::hash_pair`,
    `hash_one`, `hash_pairs_x2`, `hash_pairs_x3`, `hash_pairs_x4`, and the `hash_layer` of
    `shani`, `avx2`, `avx512` and `x86`), the tree functions, the containers of
    `verif_example.rs` and, with the `ethereum_types` feature, the implementations of
    `ethereum_types.rs`; `shani::available` (CPU feature detection) and the two memory accesses
    of `x86.rs` are opaque. The AArch64 kernel
    is extracted from the same crate compiled for `aarch64-unknown-linux-gnu`. The tree and the
    types are extracted for x86-64 only; they are the same source on AArch64;
  * **linking between extractions.** What `ssz-merkle` uses from `ssz`, and what `ssz-types`
    uses from both, is replaced in Lean by the declaration with the same Rust path in the other
    crate's extraction (`scripts/link.py`). Lean checks that the types match; the assumption is
    that the same path names the same declaration in both extractions;
  * Charon and Aeneas ignore `#[target_feature]`: the model does not say on which CPU the
    kernel may run;
  * for containers, what is verified is the code the macro generates for the structs in
    `verif_example.rs`, not the macro itself;
  * **one rewrite of the LLBC.** Aeneas does not translate the check
    `active_fields.last() == Some(&true)` of `mix_in_active_fields`: it compares with a
    promoted constant that holds a reference. `scripts/patch_active_fields.py` replaces that
    comparison with the match it computes (`false` for `None`, the bit for `Some`) before
    Aeneas runs. The script says why the meaning is the same, and fails if the pattern is
    not exactly the expected one.
* **The definitions of Aeneas' Lean library** for the `core` and `alloc` functions the model
  uses (slices, `Vec`, `to_vec`, `split_at_mut`, the slice iterator and `collect`,
  `U32::from_be_bytes`, …), and the modeling assumption that allocation never fails.
* **Hand-written models** (definitions, not axioms, so `#print axioms` does not show them):
  * `Libssz/StdModel.lean`: `as_chunks`, `as_flattened`, `Vec::into_flattened`,
    `Vec::into_boxed_slice`, `Iterator::map`, `Map::next`, `Iterator::sum`, `<usize as
    Sum>::sum` and `u8::count_ones`, from their documentation. Like every Aeneas `+`, the sum
    fails on overflow: that is the semantics of a debug build, and a release build wraps instead;
  * `Vec::reserve` as a no-op, `fun v _ => ok v` (Aeneas' model has no capacity). The real call
    panics past `isize::MAX` bytes of capacity and aborts when memory runs out, so the theorems
    that a function terminates without panicking assume that every reservation fits within
    Rust's `isize::MAX`-byte limit and in the available memory;
  * `Libssz/SszTypes/SmallVecModel.lean`: `SmallVec` as a `Vec` of its items, and its ten
    functions: six as those of `Vec`, the others as in `SmallVecModel.lean`;
  * `Libssz/EthTypesModel.lean`: `as_bytes`, `as_fixed_bytes` and `from_slice` of the eight
    hashes (the bytes; `from_slice` panics on a wrong length), and `to_little_endian` and
    `from_little_endian` of `U64`…`U512` (the 64-bit limbs, least significant first, in
    little-endian bytes; `from_little_endian` panics on more than `8 · K` bytes), from the
    sources of `fixed-hash` 0.8 and `uint` 0.10;
  * in the tree, `<[T]>::first` and `<[T]>::last` (the first and the last item, if any) and
    `Option<&T>::copied` (the identity: Aeneas represents a shared reference by its value);
  * `Libssz/Merkle/Intrinsics.lean`: `__m128i` as four 32-bit lanes and eight x86 instructions
    (`_mm_set_epi32`, `_mm_extract_epi32`, `_mm_add_epi32`, `_mm_shuffle_epi32`,
    `_mm_alignr_epi8`, `_mm_sha256msg1_epu32`, `_mm_sha256msg2_epu32`,
    `_mm_sha256rnds2_epu32`), from Intel's manual and `stdarch`; six come from
    [gattaca-com/silver](https://github.com/gattaca-com/silver). `black_box` is the identity;
  * `Libssz/Merkle/WideIntrinsics.lean`: `__m256i` and `__m512i` as eight and sixteen 32-bit
    lanes, 15 AVX2 and 14 AVX-512 intrinsics, from Intel's manual, and `x86::load_bytes` and
    `x86::store_bytes`: the sixteen bytes of a `&[u8; 16]` as a vector, and back. These two are
    the only `unsafe` memory accesses of the kernels. Their models do not speak of alignment
    or bounds, which Miri and tests at 64 different offsets check;
  * `Libssz/MerkleNeon/Intrinsics.lean`: `uint32x4_t` and eight Arm intrinsics (`vaddq_u32`,
    `vdupq_n_u32`, `vsetq_lane_u32`, `vgetq_lane_u32`, `vsha256su0q_u32`, `vsha256su1q_u32`,
    `vsha256hq_u32`, `vsha256h2q_u32`), from Arm's pseudocode, ACLE and `stdarch`.

  `difftest-merkle` runs each instruction model against the real instruction (29,730 cases on
  x86-64, on an AMD Zen 5). It catches the 6 bugs that `scripts/planted_bugs.py model` plants in
  the AVX2 and AVX-512 models. The script plants none in the SHA-NI models: 17 planted there in a
  separate manual run were all caught too. The Arm models are checked
  against vectors stored in `difftest-merkle/vectors/` by `tests/neon.rs`, which runs on an
  AArch64 machine (3,891 cases, no mismatches, on an Apple M4 Max).

  Six of the eight SHA-NI models are also proven equal, on every input, to the definition of the
  same instruction in Kraken's x64 semantics (see [Cross-check against Kraken](#cross-check-against-kraken)).
  The models stay in the trusted base: Kraken's definitions are written by hand too.
* **Around the kernels:** that `x86::Cpu::detect()`, `shani::available()` and
  `neon::available()` tell the truth about the CPU, which is what makes the `unsafe` calls of
  the kernels correct; the `sha2` crate, which hashes the pairs that no kernel does; and
  `cpuHasher` / `shaniHasher` / `neonHasher`, the Lean copies of the methods of `Sha2Hasher`,
  which only call the functions that are proven. On x86-64, the choice of the kernel is proven. The tree theorems hold for any
  hasher that computes `combine`.
* **The specification, the bridge and the statements:** EthLib at the commit below (including
  its SHA-256), `bytes`, `Agrees`/`ErrMatch`, and the theorem statements. If those were wrong,
  the theorems would say something else.

Checked by Lean, so they need no trust: the proofs; the `K` and `PAD_WK` tables of the kernels
(compared with the specification); that interleaving two, three or four hashes, or
computing eight or sixteen in lanes, does not mix them;
that hashing a level in place does not overwrite a node before reading it; the
`ZERO_HASHES` table that `build.rs` generates (the Lean kernel recomputes its 64 hashes); and
that `scripts/complete_externals_*.py` replace a fixed list of declarations and fail if any
other `axiom` is left.

## Out of scope

* The codec of `BeaconBlockBody`, `BeaconBlock` and `BeaconState`, which has no code to verify:
  in `crates/ssz-types/src/verif_example.rs` they derive only `HashTreeRoot` (their roots are
  proven).
* `SszList`, `SszVector` and `ProgressiveList` of `Deposit`: the generic encode needs an
  encoding of one width for every value of the item type, and the theorems of `Deposit` assume
  that its `proof` holds 33 roots, which the type does not enforce. Their decode is not stated
  either.
* `SszList`, `SszVector` and `ProgressiveList` roots of the containers that are not list items
  in the consensus specs and have no rows (`HistoricalBatch`, `SyncCommittee`, `SyncAggregate`,
  `ExecutionPayload`, `BeaconBlockBody`, `BeaconBlock`, `BeaconState`, the progressive
  containers, and the test containers `Uints`, `Lists`, `BasicLists` and `StateLists`).
* Vectors of length 0, which SSZ does not have: libssz accepts only the empty input, and EthLib
  any input when the items have a variable size.
* Unions ([#11](https://github.com/lambdaclass/libssz/issues/11) proposes removing them).
* The codec of the other progressive containers, which has no code to verify: in
  `crates/ssz-types/src/verif_example.rs`, `ProgressiveSingleField` and `ProgressiveSingleList`
  derive only `HashTreeRoot` (their roots are proven). `ExecutionPayloadBid` is the only one that
  derives the codec, and its encode and decode are proven.
* The two overlapping cases of `copy_within` (`ContainerEncoder::append_fixed` only uses the
  non-overlapping one, which is proven).
* `Vec<[u8; 0]>`: the theorems assume `N > 0`.
* Other architectures: outside x86-64 and little-endian AArch64, or without the instructions of
  any kernel, the `sha2` path runs.
* How long the kernels take, and that their time does not depend on the data.

## Differential tests

* `difftest/`: on the same deterministic inputs (valid encodings, mutations, random bytes,
  long lists), (A) libssz before the verification rewrite (upstream `f6c22eb`) against libssz
  now: same values, errors, re-encodings and panics; (B) the Lean model and EthLib against the
  Rust code. (B) checks the Aeneas translation, including functions without a theorem.
* `difftest-merkle/`: the CPU's SHA and SIMD instructions against their Lean models; the
  kernels against their Aeneas model, EthLib and the `sha2` crate; and the model of
  `x86::hash_layer` with each of the eight combinations of CPU features.

## Cross-check against Kraken

[Kraken](https://github.com/AeneasVerif/kraken) is a Lean semantics of x64 assembly. Its
definitions are written by hand, independently of ours, and its test suite runs each
instruction through the semantics and through the processor and compares the registers.
`kraken-crosscheck/` proves that six of the eight x86 models in
`lean/Libssz/Merkle/Intrinsics.lean` say the same as Kraken:

| libssz model | instruction | Kraken's definition |
|---|---|---|
| `_mm_add_epi32` | `paddd` | `BitVec.packedBinOp 32 (· + ·)` |
| `_mm_shuffle_epi32` | `pshufd` | `BitVec.shuffleDwords` |
| `_mm_alignr_epi8` | `palignr` | `BitVec.alignBytes` |
| `_mm_sha256msg1_epu32` | `sha256msg1` | `Sha256.msg1` |
| `_mm_sha256msg2_epu32` | `sha256msg2` | `Sha256.msg2` |
| `_mm_sha256rnds2_epu32` | `sha256rnds2` | `Sha256.rounds2` |

Each one has two theorems in `KrakenCrossCheck/X64.lean`:

```lean
theorem sha256rnds2_eq (cdgh abef wk : M128) :
    toBV (_mm_sha256rnds2_epu32 cdgh abef wk) =
      Sha256.rounds2 (toBV cdgh) (toBV abef) (toBV wk)

theorem sha256rnds2_interp (d r : RegMm) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.sha256rnds2 (.avx (.xmm d)) (.avx (.xmm r))).interp p s next =
      next (s.setAvxLegacyReg (.xmm d)
        (toBV (_mm_sha256rnds2_epu32 (x s d) (x s r) (x s .mm0))))
```

* **`*_eq`**: the two definitions are the same function, for every input (and every 8-bit
  immediate, for `pshufd` and `palignr`). `toBV` turns our four `UInt32` lanes into Kraken's
  `BitVec 128`, lane 0 in the low bits. It is a bijection (`toBV_ofBV`, `ofBV_toBV`).
* **`*_interp`**: in Kraken's interpreter, the instruction on two `xmm` registers writes to the
  destination what our model gives for the destination and the source, in that order, and
  changes nothing else. `sha256rnds2` also reads `xmm0`. This checks the order of the
  arguments, which the first theorem takes as given.

The package compiles `lean/Libssz/Merkle/Intrinsics.lean` itself, not a copy, so the theorems
are about the definitions the kernel proofs use. `Axioms.lean` reports 14 theorems that use
only Lean's standard axioms. The proofs avoid `bv_decide` and `native_decide`, which would add
trust in Lean's compiler.

Not covered:

* `_mm_set_epi32` and `_mm_extract_epi32`: Kraken has no `pinsrd` or `pextrd`.
* Which instruction, and with which operands, the compiler emits for each intrinsic. The
  theorems say what the instruction computes, not that the kernel compiles to it.
* The Arm models: Kraken's AArch64 semantics has no vector registers.

## Versions

* EthLib `cdd16763847e2a6cf52f01128cc1ce618a8c516c`.
* Aeneas `5a392f4b80a4d0d05abc240eb2a7fa70622a9a35` (Lean library and binary), with the Charon
  commit pinned in Aeneas' `charon-pin`.
* Lean `v4.35.0`, Mathlib `56a0058` (resolved through Aeneas and EthLib; see
  `lean/lake-manifest.json`).
* For `kraken-crosscheck/` only: Kraken `566929d10a5870f9d43d64e86701542faef2adb4` and the Lean
  toolchain it pins, `nightly-2026-09-21`.
