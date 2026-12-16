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
| the SHA-NI kernel (x86-64) computes `combine` | `hash_pair.spec`, `hash_pairs_x2.spec`, `hash_pairs_x4.spec`, `hash_layer.spec` | `Libssz/Merkle/Proofs/Kernel.lean` |
| the same kernel for AArch64 | the same names | `Libssz/MerkleNeon/Proofs/Kernel.lean` |
| the tree: `merkleize`, `pack`, `mix_in_length`, progressive | `merkleize.spec`, `pack.spec`, `mix_in_length.spec`, … | `Libssz/Merkle/Proofs/Tree.lean`, `Pack.lean`, `Zero.lean` |
| `hash_tree_root` of basic types, `[u8; N]`, `Vec<T>`, containers | `Validator.hash_tree_root.spec`, `VecU64.hash_tree_root.spec`, … | `Libssz/Merkle/Proofs/Types.lean`, `Vecs.lean`, `Composite.lean` |
| `SszList`, `SszVector`, bitfields, `BeaconBlock`, `BeaconState` (phase0) | `SszListU64.hash_tree_root.spec`, `BeaconState.hash_tree_root.spec`, … | `Libssz/SszTypes/Proofs/` |
| `SszList` and `SszVector`: decode generic in the item; encode of `u8`, `u64` and `[u8; M]` items | `SszList.from_ssz_bytes.spec`, `SszVector.from_ssz_bytes.spec`, `SszVectorU64.ssz_append.spec`, … | `Libssz/SszTypes/Proofs/Codec.lean` |
| `ProgressiveList` (EIP-7916), without a limit: decode generic in the item; encode of `u8`, `u64` and `[u8; M]` items; `hash_tree_root` of `bool` and `u8`…`u128` items, and generic in composite items | `ProgressiveList.from_ssz_bytes.spec`, `ProgressiveListU64.hash_tree_root.spec`, `ProgressiveList.composite_root`, … | `Libssz/SszTypes/Proofs/Progressive.lean` |
| `ProgressiveBitlist` (EIP-7916): encode, decode and `hash_tree_root` | `ProgressiveBitlist.from_ssz_bytes.spec`, `ProgressiveBitlist.ssz_append.spec`, `ProgressiveBitlist.hash_tree_root.spec` | `Libssz/SszTypes/Proofs/ProgressiveBits.lean` |
| progressive containers (EIP-7495), on the code `#[derive]` generates: one field, gaps, and `ExecutionPayloadBid` (gloas) | `ExecutionPayloadBid.hash_tree_root.spec`, `ProgressiveSingleList.hash_tree_root.spec`, … | `Libssz/SszTypes/Proofs/ProgressiveContainers.lean` |
| `ExecutionPayloadBid` (gloas) encode and decode: a progressive container encodes as a container (EIP-7495) | `ExecutionPayloadBid.encode.agrees`, `ExecutionPayloadBid.from_ssz_bytes.spec`, … | `Libssz/SszTypes/Proofs/BidCodec.lean` |
| `ExecutionPayload` (capella) encode and decode, with lists of byte lists and of `Withdrawal`; encode of a `Vec` of any fixed-size item, given the encode of a slice of items | `ExecutionPayload.encode.agrees`, `ExecutionPayload.from_ssz_bytes.spec`, `encode_fixed_list.spec`, … | `Libssz/SszTypes/Proofs/PayloadCodec.lean` |

`Axioms.lean` lists the main theorems (507: 407 for SHA-256 SSZ, and 100 for EIP-8526, see
[below](#eip-8526-shake256320-merkleization)) and prints their axioms: only Lean's standard ones
(`propext`, `Classical.choice`, `Quot.sound`), no `sorry`. `make proofs` runs it and fails if
any theorem is missing or uses another axiom (`scripts/check_axioms.py`).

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
* **Width checks of the words mixed into a root.** Since the upgrade of EthLib to `ae3feef8c`, the
  base of the commit [below](#versions), two of its functions check their argument and can fail:
  `activeFieldsWord` refuses an `active_fields` of more than 256 bits, and `lengthWord` a length
  of 2²⁵⁶ or more. The generic lemmas about EthLib's roots take any `active_fields` and any
  length, so they propagate the check instead of concluding `.ok`:
  `hashTreeRoot_progressiveContainer` (`ProgressiveContainers.lean`) gives
  `(activeFieldsWord active).map …`, and `hashTreeRoot_progressiveList_basic` and
  `hashTreeRoot_progressiveList_composite` (`Progressive.lean`) give `(lengthWord n).map …`: an
  error exactly when the word does not fit. The theorems about the Rust code still conclude `.ok`
  with the root, and none has a hypothesis about these checks: a Rust length is a `usize`, below
  2⁶⁴, and the `active_fields` of each example container is a constant that fits.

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

## EIP-8526: SHAKE256/320 Merkleization

[EIP-8526](https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md)
gives SSZ types an optional `hash=Hasher.shake256_320`: 40-byte chunks and nodes, and a parent
node that is the 40-byte SHAKE256 output of its two children. The specification is EthLib's
`EthLib.Serialization.Ssz.Eip8526` (at the EthLib commit below). The Rust code is the reference
path of `crates/ssz-merkle`: `src/keccak40.rs`, `src/merkle8526/` and the examples of
`src/verif_example_8526.rs`, extracted by `make extract-eip8526` into `lean/Libssz/Eip8526/Code/`.
The AVX-512, AVX2 and NEON paths (`eip8526-simd`) are not extracted: the Rust tests compare them
with the reference code, and `scripts/eip8526_crosscheck.py` with EthLib's Python bindings.

| What | Main theorems | Where (`lean/Libssz/Eip8526/Proofs/`) |
|---|---|---|
| the compression `shake256_pair_40` is EthLib's `combine40`, FIPS 202 `SHAKE256(left ‖ right, 320)`: the five step mappings, the 24 rounds of Keccak-f[1600], the absorb of the one 80-byte block and the squeeze | `shake256_pair_40.spec`, `Keccak.keccak_f1600_eq`, `Keccak.round_eq` | `Pair.lean`, `KeccakRounds.lean` |
| the `ZERO_HASHES_40` table that `build.rs` writes: the Lean kernel recomputes its 64 hashes | `zeroRow40_eq` | `Zero.lean` |
| bounded and progressive trees, the tree hashed in place, the zero subtrees above the chunks | `merkleize_40.spec`, `merkleize_in_place_40.spec`, `merkleize_progressive_40.spec` | `Tree.lean` |
| packing: bytes; bits, with the bits past the length ignored; whole `uint8`, `uint64`, `uint128` and `uint256` values (`uint128` two to a chunk and `uint256` one, then 8 zero bytes) | `pack_bytes_40.spec`, `pack_bits_40.spec`, `pack_basic_40.u64_spec`, `u128_spec`, `u256_spec`, `u8_spec` | `Pack.lean` |
| the roots of the basic values | `U64.Insts.…hash_tree_root_40.spec`, … | `Pack.lean` |
| mix-ins: the length, a `CompatibleUnion` selector (1 to 127), a `Union` selector (0 to 127), `active_fields` | `mix_in_length_40.spec`, `mix_in_selector_40.spec`, `mix_in_union_selector_40.spec`, `mix_in_active_fields_40.spec` | `MixIn.lean` |
| Merkle branches: the depth of a generalized index, the branch indices, `calculate_merkle_root_40`, `verify_merkle_proof_40`, with every error case | `gindex_depth_40.spec`, `get_branch_indices.spec`, `calculate_merkle_root_40.spec`, `verify_merkle_proof_40.spec` | `Proof.lean` |
| **binding of a branch**: two different branches that both verify for the same index and root give two distinct 80-byte inputs of `shake256_320` with the same output | `verify_merkle_proof_40.binding` | `Proof.lean` |
| the roots of the examples: vectors of `uint64`, `uint128` and `uint256`, a `Bitvector[577]`, `List[ByteVector[80], 4]`, `List[uint64, 9]`, `ByteList[100]`, `Bitlist[600]`, `ProgressiveList[uint64]`, a `uint64`, and the containers and unions `#[derive(HashTreeRoot40)]` generates: `Container`, `ProgressiveContainer` (with a gap), `CompatibleUnion`, `Union` | `vector_a_root.spec`, …, `E.hash_tree_root_40.spec`, `Square.hash_tree_root_40.spec`, `Pair.hash_tree_root_40.spec`, `MaybeU16.hash_tree_root_40.spec` | `Roots.lean`, `RootsBasic.lean`, `RootsBits.lean`, `RootsUnion.lean` |
| **binding of the roots**: two values of an example type with the same root are equal (equal bits, for the bitfields), or their commitment trees give two distinct 80-byte inputs of `shake256_320` with the same output | `vector_a_root.binding`, …, `Pair.binding`, `MaybeU16.binding` | the same files |

How to read the statements:

* `Agrees40 r spec` (`Basic.lean`) holds when Rust returns a node and EthLib returns the same
  bytes, or both return an error. The specs also say which error Rust returns, and when.
* `chunksOf` turns a slice of nodes into EthLib's array of chunks, and `bitsOf` the bytes of a
  bitfield into EthLib's `Array Bool`. The `*V` functions of the `Roots` files encode the example
  values into EthLib's `Value`; they are injective, and the values they give fit (`Fits`) the
  types.
* The compression is EthLib's `combine40` everywhere. Only `Pair.lean`, `KeccakRounds.lean` and
  the zero table look inside SHAKE256; the other proofs use `combine40` as an opaque function.
* **Binding.** `verify_merkle_proof_40.binding` composes the verifier theorem with EthLib's
  `verifyMerkleProof40_binding`. Each `*.binding` of the roots composes the root theorem with
  EthLib's `hashTreeRoot8526_binding` (`binding_transfer`, `SpecRoots.lean`): the conclusion is
  `x = y ∨ Collides40 shape (toV x) (toV y)`, where `Collides40` exhibits the collision
  (`findMessageCollision40` on the two commitment trees). `MaybeU16`, an ordinary union, has no
  `Desc` in EthLib: its root is `hashTreeRootWithHash` over `TaggedDesc`, and its binding is
  proven directly (the root hashes one 80-byte message, which determines the value).
* The derived roots first run `Schema40::validate` on the type's schema; the Lean kernel
  evaluates its model on each schema of the examples.

Two differences with EthLib's functions, both on purpose. `difftest-8526` checks the answer of each
side on them:

* `mix_in_active_fields_40` refuses an empty `active_fields`, or one that ends with `false`
  (`InvalidActiveFields`, proven in `mix_in_active_fields_40.spec`); EthLib's
  `mixInActiveFields40` only checks the length, so it gives a root for up to 256 entries and an
  error for more. EIP-7495 makes those configurations illegal, and each would hash like another
  one.
* `get_branch_indices(1)` is `Ok([])` (proven in `get_branch_indices.spec`): the root is at depth 0
  and its branch is empty. EthLib's `getBranchIndices 1` is the error `.rootHasNoBranch`, but its
  EIP-8526 `buildProof40` follows the same convention as Rust: it gives the empty branch for index
  1, without calling `getBranchIndices`. For every index above 1 the two lists must be equal, and
  both sides refuse 0.

Not covered:

* the multiproofs (`calculate_multi_merkle_root_40`, `verify_merkle_multiproof_40`), the typed
  paths and selector claims (`path.rs`, `verify_*_with_selectors_40`), and
  `Schema40::is_compatible_with`, which `difftest-8526` checks;
* the `Shake<…>` wrappers of `crates/ssz-types` (the examples' entry points call the same
  functions of `ssz-merkle`), and the derive macro itself: what is verified is the code it
  generates for the types of `verif_example_8526.rs`;
* the whole-element packing theorems (`pack_basic_40.*_spec`, `pack_u*.spec`) and the
  progressive-list root assume `values.length + 40 ≤ usize::MAX`, which every slice of `u64` or
  wider values meets (a slice holds at most `isize::MAX` bytes).

### Planted bugs

`scripts/planted_bug_matrix_8526.py` plants one minimal bug at a time in the Rust code and runs
four checks: `cargo test --features eip8526`, the 13,445 cases of `eip8526_crosscheck.py` against
EthLib's Python bindings, `make extract-eip8526` then `make proofs` (the proofs must still build
with standard axioms), and `make difftest-8526`. The last row is a positive control.

* A check only counts as `fails` when its output shows a failed test, a mismatch or a proof that no
  longer holds. A check that runs out of time is a `TIMEOUT`, and one that fails for another reason
  (a build error, a missing tool) an `ERROR`: the bug is then not counted as killed, and the script
  exits with an error.
* The bugs are planted in the checkout itself, so the script only starts when
  `git status --porcelain` is empty. After each bug, also when it is interrupted, it puts back the
  source file, the generated model and the LLBC, and checks that `git status` is empty again. Its
  logs go to a temporary directory outside the repository, which it prints first.

| # | Planted bug | File | cargo | crosscheck | lean | difftest | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | SHAKE256 domain separator 0x1f -> 0x01 | `keccak40.rs` | fails | fails | fails | fails | killed |
| 2 | uint128 packing stride: two values spread over 40 bytes, not 32 + 8 padding | `mod.rs` | fails | fails | fails | fails | killed |
| 3 | mix_in_length_40 mixes in length + 1 | `mod.rs` | fails | fails | fails | fails | killed |
| 4 | calculate_merkle_root_40 swaps left and right children | `proof.rs` | fails | fails | fails | fails | killed |
| 5 | CompatibleUnion options compared with themselves only | `schema.rs` | fails | passes | passes | fails | killed |
| 6 | SelectorClaim40 mismatch accepted in verify_merkle_proof_with_selectors_40 | `proof.rs` | fails | passes | passes | passes | killed |
| 7 | positive control: a comment reworded on the same line | `keccak40.rs` | passes | passes | passes | passes | PASS |

The proofs do not catch bugs 5 and 6, which are outside what they cover: `Schema40::validate` is
modeled by hand (`difftest-8526` compares the model with the Rust function and catches bug 5), and
the selector claims are not extracted (the Rust tests catch bug 6).

## Layout

```
lean/
  Libssz/Code/                 Aeneas model of crates/ssz (the codec)
  Libssz/Merkle/Code/          Aeneas model of crates/ssz-merkle (x86-64: SHA-NI kernel, tree)
  Libssz/MerkleNeon/Code/      Aeneas model of the AArch64 kernel (crates/ssz-merkle/src/neon.rs)
  Libssz/SszTypes/Code/        Aeneas model of crates/ssz-types
  Libssz/**/Proofs/            the proofs
  Libssz/StdModel.lean         hand-written models of six core/alloc functions
  Libssz/Merkle/Intrinsics.lean, Libssz/MerkleNeon/Intrinsics.lean
                               hand-written models of the SHA/SIMD instructions
  Libssz/SszTypes/SmallVecModel.lean
                               hand-written model of SmallVec
  Libssz/Eip8526/Code/         Aeneas model of the EIP-8526 code of crates/ssz-merkle
  Libssz/Eip8526/Proofs/       the EIP-8526 proofs
  Libssz/Eip8526/SchemaModel.lean
                               hand-written model of Schema40::validate
  Axioms.lean                  the main theorems and their axioms
  DiffTest*.lean               executables that run the model and EthLib, for difftest/
scripts/                       post-processing of the Aeneas output, and proof generators
difftest/                      libssz vs libssz before the rewrite vs Lean model vs EthLib
difftest-merkle/               SHA kernels: CPU vs instruction models vs Aeneas model vs EthLib vs sha2
difftest-8526/                 EIP-8526: Rust vs Aeneas model vs EthLib, and the validate model vs Rust
kraken-crosscheck/             the x86 instruction models vs Kraken's x64 semantics (a Lake
                               package of its own)
```

Pipeline:

```
crates/ssz         ──charon──▶ libssz.llbc              ──aeneas──▶ lean/Libssz/Code/
crates/ssz-merkle  ──charon──▶ libssz-merkle-shani.llbc ──aeneas──▶ lean/Libssz/Merkle/Code/
  (for aarch64)    ──charon──▶ libssz-merkle-neon.llbc  ──aeneas──▶ lean/Libssz/MerkleNeon/Code/
crates/ssz-types   ──charon──▶ libssz-types.llbc        ──aeneas──▶ lean/Libssz/SszTypes/Code/
crates/ssz-merkle  ──charon──▶ libssz-merkle-8526.llbc  ──aeneas──▶ lean/Libssz/Eip8526/Code/
  (EIP-8526)
                   (each FunsExternal.lean is completed by scripts/complete_externals_*.py)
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
make difftest   # builds the Lean executables, then cargo test --release in the difftest crates
```

`make proofs` does not need Charon or Aeneas: the generated model is committed. To regenerate it
after changing the Rust code, install Charon and Aeneas at the versions below (Aeneas'
`make setup-charon` builds the matching Charon) and run:

```bash
make extract CHARON=/path/to/charon AENEAS=/path/to/aeneas
```

`git diff lean/` then shows how the model changed, and `make proofs` whether the proofs still
hold. `make extract-eip8526` and `make difftest-8526` regenerate and test only the EIP-8526 model.
The planted-bug matrix (see [Planted bugs](#planted-bugs)) also needs EthLib's Python bindings. They
are built once, with [uv](https://docs.astral.sh/uv/), in Lake's checkout of the EthLib commit that
the proofs use. From the repository root:

```bash
(cd verification/lean && lake build @EthLib/Exports)
(cd verification/lean/.lake/packages/EthLib && ETHLIB_SKIP_LAKE=1 uv sync --locked)
```

Then, also from the repository root and with nothing uncommitted:

```bash
python3 -I verification/scripts/planted_bug_matrix_8526.py \
    --charon /path/to/charon --aeneas /path/to/aeneas   # or with both in the PATH
python3 -I verification/scripts/planted_bug_matrix_8526.py --only 1 7   # only these rows
```

`--ethlib` takes another EthLib checkout with the bindings built.

The cross-check against Kraken is a separate target, because Kraken pins another Lean toolchain:

```bash
make kraken-crosscheck   # lake build in kraken-crosscheck/ + the axioms check
```

The first run downloads that toolchain and Kraken. It needs neither Mathlib nor Aeneas.

## What has to be trusted

* **Lean:** the kernel of the version in `lean/lean-toolchain`, the three standard axioms, and
  Mathlib's `.olean` files from its build cache.
* **Rust to Lean:**
  * the rustc frontend Charon uses, Charon and Aeneas at the versions below;
  * the codec is extracted with the `verif-example` feature and no `--opaque`; Aeneas runs with
    `-filter-trait-methods` so unused `Iterator` methods are left out;
  * Merkleization is extracted starting from the kernel (`shani::hash_pair`, `hash_pairs_x2`,
    `hash_pairs_x4`, `hash_layer`), the tree functions and the containers of
    `verif_example.rs`; `shani::available` (CPU feature detection) is opaque. The AArch64 kernel
    is extracted from the same crate compiled for `aarch64-unknown-linux-gnu`. The tree and the
    types are extracted for x86-64 only; they are the same source on AArch64;
  * **linking between extractions.** What `ssz-merkle` uses from `ssz`, and what `ssz-types`
    uses from both, is replaced in Lean by the declaration with the same Rust path in the other
    crate's extraction (`scripts/link.py`). Lean checks that the types match; the assumption is
    that the same path names the same declaration in both extractions;
  * Charon and Aeneas ignore `#[target_feature]`: the model does not say on which CPU the
    kernel may run;
  * for containers, what is verified is the code the macro generates for the structs in
    `verif_example.rs`, not the macro itself.
* **The definitions of Aeneas' Lean library** for the `core` and `alloc` functions the model
  uses (slices, `Vec`, `to_vec`, `split_at_mut`, the slice iterator and `collect`,
  `U32::from_be_bytes`, …), and the modeling assumption that allocation never fails.
* **Hand-written models** (definitions, not axioms, so `#print axioms` does not show them):
  * `Libssz/StdModel.lean`: `as_chunks`, `as_flattened`, `Vec::into_flattened`,
    `Vec::into_boxed_slice`, `Iterator::map` and `Map::next`, from their documentation;
  * `Vec::reserve` as a no-op, `fun v _ => ok v` (Aeneas' model has no capacity). The real call
    panics past `isize::MAX` bytes of capacity and aborts when memory runs out, so the theorems
    that a function terminates without panicking assume that every reservation fits within
    Rust's `isize::MAX`-byte limit and in the available memory;
  * `Libssz/SszTypes/SmallVecModel.lean`: `SmallVec` as a `Vec` of its items;
  * `Libssz/Merkle/Intrinsics.lean`: `__m128i` as four 32-bit lanes and eight x86 instructions
    (`_mm_set_epi32`, `_mm_extract_epi32`, `_mm_add_epi32`, `_mm_shuffle_epi32`,
    `_mm_alignr_epi8`, `_mm_sha256msg1_epu32`, `_mm_sha256msg2_epu32`,
    `_mm_sha256rnds2_epu32`), from Intel's manual and `stdarch`; six come from
    [gattaca-com/silver](https://github.com/gattaca-com/silver). `black_box` is the identity;
  * `Libssz/MerkleNeon/Intrinsics.lean`: `uint32x4_t` and eight Arm intrinsics (`vaddq_u32`,
    `vdupq_n_u32`, `vsetq_lane_u32`, `vgetq_lane_u32`, `vsha256su0q_u32`, `vsha256su1q_u32`,
    `vsha256hq_u32`, `vsha256h2q_u32`), from Arm's pseudocode, ACLE and `stdarch`.

  `difftest-merkle` runs each instruction model against the real instruction (10,970 cases on
  x86-64, and it caught 17 of 17 bugs planted in the models). The Arm models are checked
  against vectors stored in `difftest-merkle/vectors/` by `tests/neon.rs`, which runs on an
  AArch64 machine (3,891 cases, no mismatches, on an Apple M4 Max).

  Six of the eight x86 models are also proven equal, on every input, to the definition of the
  same instruction in Kraken's x64 semantics (see [Cross-check against Kraken](#cross-check-against-kraken)).
  The models stay in the trusted base: Kraken's definitions are written by hand too.
* **EIP-8526:** the model of `Schema40::validate` (`Libssz/Eip8526/SchemaModel.lean`): Aeneas does
  not translate its loops (early returns, breaks out of nested loops), so the extraction keeps it
  opaque and the model is written by hand from `schema.rs`, check for check and in the same order.
  `difftest-8526` runs it against the Rust function (6,006 legal and illegal schemas, and 6,006
  compatibility pairs). The model only speaks about finite, acyclic `Schema40` trees, the values of
  the inductive Lean type. They cover every schema that `#[derive(HashTreeRoot40)]` and the
  `Shake<T>` wrappers build from the basic types (associated constants, which rustc does not let
  depend on themselves). Handwritten Rust can also make a cyclic schema out of `'static`
  references (`static S: Schema40 = Schema40::ProgressiveList(&S)`): it is outside the Lean model,
  and nothing is claimed about `validate` on it. `Vec::try_reserve_exact` always succeeds and
  `TryReserveError` is `Unit` (`scripts/complete_externals_8526.py`): the theorems are about runs
  where every reservation succeeds; Rust returns `AllocationFailed` otherwise. Also the `Desc`s of
  the example types (`SpecRoots.lean`) and the encodings of their values (`*V`), which appear in
  the statements.
* **The unverified dispatch to the kernels:** the `unsafe` calls in `Sha2Hasher` are correct if
  `shani::available()` / `neon::available()` tell the truth about the CPU; the fallback path
  with the `sha2` crate; and `shaniHasher` / `neonHasher`, the Lean copies of what
  `Sha2Hasher` does when the CPU has the SHA instructions. The tree theorems hold for any
  hasher that computes `combine`.
* **The specification, the bridge and the statements:** EthLib at the commit below (including
  its SHA-256), `bytes`, `Agrees`/`ErrMatch`, and the theorem statements. If those were wrong,
  the theorems would say something else.

Checked by Lean, so they need no trust: the proofs; the `K` and `PAD_WK` tables of the kernels
(compared with the specification); that interleaving two or four hashes does not mix them;
that hashing a level in place does not overwrite a node before reading it; the
`ZERO_HASHES` table that `build.rs` generates (the Lean kernel recomputes its 64 hashes); and
that `scripts/complete_externals_*.py` replace a fixed list of declarations and fail if any
other `axiom` is left.

## Out of scope

* Encode and decode of other containers with lists (`BeaconBlock`, `BeaconState`): only their
  roots are proven.
* Encode of `SszVector` and `ProgressiveList` of items other than `u8`, `u64` and `[u8; M]`.
  For `SszList`, other fixed-size items need a proof of their `ssz_append_fixed_slice`.
* Vectors of length 0, which SSZ does not have: libssz accepts only the empty input, and EthLib
  any input when the items have a variable size.
* Unions, the encode and decode of the other progressive containers, `mix_in_active_fields`
  (the derive computes the `active_fields` node itself), `ethereum_types.rs`.
* The two overlapping cases of `copy_within` (`ContainerEncoder::append_fixed` only uses the
  non-overlapping one, which is proven).
* `Vec<[u8; 0]>`: the theorems assume `N > 0`.
* Other architectures: outside x86-64 and little-endian AArch64, or without the SHA
  instructions, the kernels are not used and the `sha2` path runs.

## Differential tests

* `difftest/`: on the same deterministic inputs (valid encodings, mutations, random bytes,
  long lists), (A) libssz before the verification rewrite (upstream `f6c22eb`) against libssz
  now: same values, errors, re-encodings and panics; (B) the Lean model and EthLib against the
  Rust code. (B) checks the Aeneas translation, including functions without a theorem.
* `difftest-merkle/`: the CPU's SHA and SIMD instructions against their Lean models, and the
  SHA-NI kernel against its Aeneas model, EthLib and the `sha2` crate.
* `difftest-8526/`: the EIP-8526 code (the compression, the zero table, the trees, packing,
  mix-ins, branches and the roots of every example) against its Aeneas model, which must give
  the same value or error, and against EthLib's `EthLib.Serialization.Ssz.Eip8526`: the test
  vectors of the EIP and of the examples, then generated inputs, 12,144 cases.
  In 49 of them Rust and EthLib differ on purpose (see [above](#eip-8526-shake256320-merkleization)),
  and EthLib's answer is checked against the one expected of it: 45 `active_fields` that only Rust
  refuses, where EthLib must give the root of that exact word, and 4 branches of the root, which
  only `getBranchIndices` refuses (`ROOT_HAS_NO_BRANCH`). An `active_fields` of more than 256
  entries must be refused by both. The branch indices of the 305 indices above 1 must be the same
  list in Rust, in the model and in EthLib. It also runs the model of `Schema40::validate` and of
  `is_compatible_with` against the Rust functions (12,012 cases).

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

* EthLib `31cc00bf60df96ac400d489ee833703d2e5fa30e`, from
  [lambdaclass/EthLib](https://github.com/lambdaclass/EthLib): upstream
  `ae3feef8c7356882a6cc3bf28d9d81e06381aca1` with EIP-8526 (`EthLib.Serialization.Ssz.Eip8526` and
  its proofs), which is [ethereum/EthLib#6435](https://github.com/ethereum/EthLib/pull/6435).
* Aeneas `b89ab1eb38812ae8d668fae9974bbb92ca3eb37f` (Lean library and binary), with the Charon
  commit pinned in Aeneas' `charon-pin`.
* Lean `v4.36.0`, Mathlib `fc4f59e` (resolved through Aeneas and EthLib; see
  `lean/lake-manifest.json`).
* For `kraken-crosscheck/` only: Kraken `566929d10a5870f9d43d64e86701542faef2adb4` and the Lean
  toolchain it pins, `nightly-2026-09-21`.
