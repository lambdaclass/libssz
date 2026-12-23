module
public import Libssz.Merkle.Proofs.Composite
public import Libssz.Proofs.EthTypes
@[expose] public section

/-!
# `ethereum_types`: the roots of the hashes `H32` … `H520` and the integers `U64` … `U512`

With the `ethereum_types` feature, `ssz-merkle` implements `HashTreeRoot` for the types of the
crate `ethereum-types`, with the SSZ types of the codec (`Libssz/Proofs/EthTypes.lean`):

* a hash `Hn` is EthLib's `byteVector n`; its root is the root of its bytes (`as_fixed_bytes`);
* `U64`, `U128` and `U256` are `uint64`, `uint128` and `uint256`; their root is the root of their
  little-endian bytes (`to_little_endian`) as a byte array, which is the same node;
* `U512` is a `byteVector 64` of its little-endian bytes, as in the codec.

Up to 32 bytes the root is the bytes padded with zeros, for any hasher; past 32 bytes
(`H264`, `H512`, `H520`, `U512`) the hasher has to be `Lawful`.

`is_basic_type` is EthLib's `isBasic` of the type of the root theorem: false for the hashes and
`U512`, true for the other integers. The rows of the hashes and of `U512` give the root of a
`Vec` of them, a `List[byteVector n, len]`. A `Vec` of `U64`, `U128` or `U256` is packed: its
root is that of `List[uint64, len]` and so on (`vec_uint_root.spec`). The functions of
`ethereum-types` have hand-written models (`Libssz/EthTypesModel.lean`).
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes limbsValue bytes_flatMap_limbBytes)
open EthLib.Serialization.Ssz

namespace Libssz.Merkle

/-! ## EthLib: an integer that fits in one node -/

/-- **The root of a `uint` of 1 to 32 bytes, whose value fits, is the root of its bytes**: both
are its encoding, padded with zeros to one node. -/
theorem hashTreeRoot_uint_eq_byteVector (width n : Nat) (h0 : 0 < width) (h32 : width ≤ 32)
    (hn : n < 2 ^ (8 * width)) :
    hashTreeRoot (.uint width) (.uint n) =
      hashTreeRoot (.byteVector width) (.bytes (uintBytes width n)) := by
  have hsz : (uintBytes width n).size = width := uintBytes_size width n
  have hfit : uintFits width n = true := by
    simp [uintFits, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]
  rw [hashTreeRoot_leaf (.uint width) (.uint n) (uintBytes width n) rfl rfl
      (by simp [serialize, hfit]) (by omega) (by omega)]
  have hbv := hashTreeRoot_byteVector (uintBytes width n)
  rw [hsz, packBytes_one _ (by omega) (by omega)] at hbv
  rw [hbv]
  simp [depthFor_one, subtreeAt_leaf, hsz]

section Roots

variable {H : Type} (inst : Sha256Hasher H) (h : H) (hl : Lawful inst h)

/-! ## The generic proofs -/

/-- The root of a hash of at most 32 bytes: the EthLib root of its bytes as a `byteVector N`,
for any hasher. -/
theorem hash_root_small.spec {N : Std.Usize} (a : Std.Array Std.U8 N) (hN : N.val ≤ 32) :
    (do
      let b ← Libssz.EthTypesModel.as_fixed_bytes a
      ArrayU8N.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst b h) ⦃ r =>
      hashTreeRoot (.byteVector N.val) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  simp only [Libssz.EthTypesModel.as_fixed_bytes, bind_ok]
  exact ArrayU8N.hash_tree_root_small.spec inst h a hN

include hl in
/-- The root of a hash of `N` bytes: the EthLib root of its bytes as a `byteVector N`, for a
lawful hasher. -/
theorem hash_root.spec {N : Std.Usize} (a : Std.Array Std.U8 N) :
    (do
      let b ← Libssz.EthTypesModel.as_fixed_bytes a
      ArrayU8N.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst b h) ⦃ r =>
      hashTreeRoot (.byteVector N.val) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  simp only [Libssz.EthTypesModel.as_fixed_bytes, bind_ok]
  exact ArrayU8N.hash_tree_root.spec inst h hl a

/-- The root of an integer of `K > 0` limbs and `M = 8 · K ≤ 32` bytes: the EthLib root of its
value as a `uint M`, for any hasher. -/
theorem uint_root.spec {K : Std.Usize} (M : Std.Usize) (hM : M.val = 8 * K.val)
    (hK : 0 < K.val) (hM32 : M.val ≤ 32) (x : Std.Array Std.U64 K) :
    (do
      let a ← Libssz.EthTypesModel.to_little_endian M hM x
      ArrayU8N.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h) ⦃ r =>
      hashTreeRoot (.uint M.val) (.uint (limbsValue x.val)) = .ok (bytes r.val) ⦄ := by
  simp only [Libssz.EthTypesModel.to_little_endian, bind_ok]
  apply WP.spec_mono (ArrayU8N.hash_tree_root_small.spec inst h _ hM32)
  intro r hr
  have hlen : x.val.length = K.val := by simp
  have hn : limbsValue x.val < 2 ^ (8 * M.val) := by
    have := Libssz.Proofs.limbsValue_lt x.val
    rw [hlen] at this
    rw [hM, ← Nat.mul_assoc]; exact this
  rw [hashTreeRoot_uint_eq_byteVector M.val _ (by omega) hM32 hn, ← hr, Array.make_val,
    bytes_flatMap_limbBytes, hlen, hM]

/-! ## The hashes -/

/-- **`H32`**: the `hash_tree_root` is the EthLib one for `byteVector 4`, for any hasher. -/
theorem EthH32.hash_tree_root.spec (a : ethereum_types.hash.H32) :
    ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 4) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    ethereum_types.hash.H32.as_fixed_bytes
  exact hash_root_small.spec inst h a (by decide)

/-- **`H64`**: the `hash_tree_root` is the EthLib one for `byteVector 8`, for any hasher. -/
theorem EthH64.hash_tree_root.spec (a : ethereum_types.hash.H64) :
    ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 8) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    ethereum_types.hash.H64.as_fixed_bytes
  exact hash_root_small.spec inst h a (by decide)

/-- **`H128`**: the `hash_tree_root` is the EthLib one for `byteVector 16`, for any hasher. -/
theorem EthH128.hash_tree_root.spec (a : primitive_types.H128) :
    primitive_types.H128.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 16) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold primitive_types.H128.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.H128.as_fixed_bytes
  exact hash_root_small.spec inst h a (by decide)

/-- **`H160`**: the `hash_tree_root` is the EthLib one for `byteVector 20`, for any hasher. -/
theorem EthH160.hash_tree_root.spec (a : primitive_types.H160) :
    primitive_types.H160.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 20) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold primitive_types.H160.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.H160.as_fixed_bytes
  exact hash_root_small.spec inst h a (by decide)

/-- **`H256`**: the `hash_tree_root` is the EthLib one for `byteVector 32`, for any hasher. -/
theorem EthH256.hash_tree_root.spec (a : primitive_types.H256) :
    primitive_types.H256.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 32) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold primitive_types.H256.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.H256.as_fixed_bytes
  exact hash_root_small.spec inst h a (by decide)

include hl in
/-- **`H264`**: the `hash_tree_root` is the EthLib one for `byteVector 33`, for a lawful
hasher. -/
theorem EthH264.hash_tree_root.spec (a : ethereum_types.hash.H264) :
    ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 33) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    ethereum_types.hash.H264.as_fixed_bytes
  exact hash_root.spec inst h hl a

include hl in
/-- **`H512`**: the `hash_tree_root` is the EthLib one for `byteVector 64`, for a lawful
hasher. -/
theorem EthH512.hash_tree_root.spec (a : primitive_types.H512) :
    primitive_types.H512.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 64) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold primitive_types.H512.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.H512.as_fixed_bytes
  exact hash_root.spec inst h hl a

include hl in
/-- **`H520`**: the `hash_tree_root` is the EthLib one for `byteVector 65`, for a lawful
hasher. -/
theorem EthH520.hash_tree_root.spec (a : ethereum_types.hash.H520) :
    ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst a h ⦃ r =>
      hashTreeRoot (.byteVector 65) (.bytes (bytes a.val)) = .ok (bytes r.val) ⦄ := by
  unfold ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    ethereum_types.hash.H520.as_fixed_bytes
  exact hash_root.spec inst h hl a

/-! ## The integers -/

/-- **`U64`**: the `hash_tree_root` is the EthLib one for `uint64`, for any hasher. -/
theorem EthU64.hash_tree_root.spec (x : ethereum_types.uint.U64) :
    ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst x h ⦃ r =>
      hashTreeRoot Desc.uint64 (.uint (limbsValue x.val)) = .ok (bytes r.val) ⦄ := by
  unfold ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    ethereum_types.uint.U64.to_little_endian
  exact uint_root.spec inst h 8#usize (by rfl) (by decide) (by decide) x

/-- **`U128`**: the `hash_tree_root` is the EthLib one for `uint128`, for any hasher. -/
theorem EthU128.hash_tree_root.spec (x : primitive_types.U128) :
    primitive_types.U128.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst x h ⦃ r =>
      hashTreeRoot Desc.uint128 (.uint (limbsValue x.val)) = .ok (bytes r.val) ⦄ := by
  unfold primitive_types.U128.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.U128.to_little_endian
  exact uint_root.spec inst h 16#usize (by rfl) (by decide) (by decide) x

/-- **`U256`**: the `hash_tree_root` is the EthLib one for `uint256`, for any hasher. -/
theorem EthU256.hash_tree_root.spec (x : primitive_types.U256) :
    primitive_types.U256.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst x h ⦃ r =>
      hashTreeRoot Desc.uint256 (.uint (limbsValue x.val)) = .ok (bytes r.val) ⦄ := by
  unfold primitive_types.U256.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.U256.to_little_endian
  exact uint_root.spec inst h 32#usize (by rfl) (by decide) (by decide) x

include hl in
/-- **`U512`**: the `hash_tree_root` is the EthLib one for `byteVector 64`, of the 64
little-endian bytes of its value, for a lawful hasher. -/
theorem EthU512.hash_tree_root.spec (x : primitive_types.U512) :
    primitive_types.U512.Insts.Libssz_merkleHashTreeRoot.hash_tree_root inst x h ⦃ r =>
      hashTreeRoot (.byteVector 64) (.bytes (uintBytes 64 (limbsValue x.val))) =
        .ok (bytes r.val) ⦄ := by
  unfold primitive_types.U512.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
    primitive_types.U512.to_little_endian
  simp only [Libssz.EthTypesModel.to_little_endian, bind_ok]
  apply WP.spec_mono (ArrayU8N.hash_tree_root.spec inst h hl _)
  intro r hr
  rw [← hr, Array.make_val, bytes_flatMap_limbBytes, Array.length_eq]
  rfl

/-! ## Lists: the rows of the composite types -/

/-- **The rows of `H32`**: one node, its root. -/
theorem EthH32.rows :
    Rows inst h ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot (.byteVector 4)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH32.hash_tree_root.spec inst h x)

/-- **The rows of `H64`**: one node, its root. -/
theorem EthH64.rows :
    Rows inst h ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot (.byteVector 8)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH64.hash_tree_root.spec inst h x)

/-- **The rows of `H128`**: one node, its root. -/
theorem EthH128.rows :
    Rows inst h primitive_types.H128.Insts.Libssz_merkleHashTreeRoot (.byteVector 16)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH128.hash_tree_root.spec inst h x)

/-- **The rows of `H160`**: one node, its root. -/
theorem EthH160.rows :
    Rows inst h primitive_types.H160.Insts.Libssz_merkleHashTreeRoot (.byteVector 20)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH160.hash_tree_root.spec inst h x)

/-- **The rows of `H256`**: one node, its root. -/
theorem EthH256.rows :
    Rows inst h primitive_types.H256.Insts.Libssz_merkleHashTreeRoot (.byteVector 32)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH256.hash_tree_root.spec inst h x)

include hl in
/-- **The rows of `H264`**: one node, its root, for a lawful hasher. -/
theorem EthH264.rows :
    Rows inst h ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot (.byteVector 33)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH264.hash_tree_root.spec inst h hl x)

include hl in
/-- **The rows of `H512`**: one node, its root, for a lawful hasher. -/
theorem EthH512.rows :
    Rows inst h primitive_types.H512.Insts.Libssz_merkleHashTreeRoot (.byteVector 64)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH512.hash_tree_root.spec inst h hl x)

include hl in
/-- **The rows of `H520`**: one node, its root, for a lawful hasher. -/
theorem EthH520.rows :
    Rows inst h ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot (.byteVector 65)
      (fun a => .bytes (bytes a.val)) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthH520.hash_tree_root.spec inst h hl x)

include hl in
/-- **The rows of `U512`**: one node, its root, for a lawful hasher. -/
theorem EthU512.rows :
    Rows inst h primitive_types.U512.Insts.Libssz_merkleHashTreeRoot (.byteVector 64)
      (fun x => .bytes (uintBytes 64 (limbsValue x.val))) (fun _ => True) 0 :=
  Rows.of_default inst h _ _ _ _ rfl (fun _ _ => rfl)
    (fun x _ => EthU512.hash_tree_root.spec inst h hl x)

include hl in
/-- **`Vec<H32>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 4, len]`,
for a lawful hasher. -/
theorem VecEthH32.hash_tree_root.spec (v : alloc.vec.Vec ethereum_types.hash.H32) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 4) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 4) rfl _ _ 0 (EthH32.rows inst h) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H64>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 8, len]`,
for a lawful hasher. -/
theorem VecEthH64.hash_tree_root.spec (v : alloc.vec.Vec ethereum_types.hash.H64) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 8) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 8) rfl _ _ 0 (EthH64.rows inst h) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H128>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 16, len]`,
for a lawful hasher. -/
theorem VecEthH128.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.H128) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 16) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 16) rfl _ _ 0 (EthH128.rows inst h) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H160>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 20, len]`,
for a lawful hasher. -/
theorem VecEthH160.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.H160) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 20) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 20) rfl _ _ 0 (EthH160.rows inst h) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H256>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 32, len]`,
for a lawful hasher. -/
theorem VecEthH256.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.H256) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 32) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 32) rfl _ _ 0 (EthH256.rows inst h) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H264>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 33, len]`,
for a lawful hasher. -/
theorem VecEthH264.hash_tree_root.spec (v : alloc.vec.Vec ethereum_types.hash.H264) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 33) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 33) rfl _ _ 0 (EthH264.rows inst h hl) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H512>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 64, len]`,
for a lawful hasher. -/
theorem VecEthH512.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.H512) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 64) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 64) rfl _ _ 0 (EthH512.rows inst h hl) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<H520>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 65, len]`,
for a lawful hasher. -/
theorem VecEthH520.hash_tree_root.spec (v : alloc.vec.Vec ethereum_types.hash.H520) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 65) v.length)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 65) rfl _ _ 0 (EthH520.rows inst h hl) v
    (fun _ _ => trivial)

include hl in
/-- **`Vec<U512>`**: the `hash_tree_root` is the EthLib one for `List[byteVector 64, len]`,
for a lawful hasher. -/
theorem VecEthU512.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.U512) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list (.byteVector 64) v.length)
        (.seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) =
          .ok (bytes r.val) ⦄ :=
  vec_composite_root inst h hl _ _ rfl (.byteVector 64) rfl _ _ 0 (EthU512.rows inst h hl) v
    (fun _ _ => trivial)

/-! ## Lists: the packed integers -/

include hl in
/-- The root of a `Vec` of integers of `K` limbs and `M = 8 · K` bytes, which are basic: the
items are packed, through the codec's default `ssz_fixed_slice_to_vec`. It is EthLib's root
for `List[uint M, len]`, for a lawful hasher. -/
theorem vec_uint_root.spec {K : Std.Usize} (HI : HashTreeRoot (Std.Array Std.U64 K))
    (EI : libssz_codec.encode.SszEncode (Std.Array Std.U64 K)) (M : Std.Usize)
    (hM : M.val = 8 * K.val) (hbasic : HI.is_basic_type = ok true)
    (hfix : EI.is_fixed_size = ok true) (hw : EI.fixed_size = ok M)
    (hdef : EI.ssz_fixed_slice_to_vec =
      libssz_codec.encode.SszEncode.ssz_fixed_slice_to_vec.default EI)
    -- the slice encode appends the little-endian bytes of the items
    (hslice : ∀ (s : Slice (Std.Array Std.U64 K)) (b : alloc.vec.Vec Std.U8),
      b.length + M.val * s.length ≤ Usize.max →
      EI.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++
          concatParts (s.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄)
    (v : alloc.vec.Vec (Std.Array Std.U64 K)) (hsz : M.val * v.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root HI EI inst v h ⦃ r =>
      hashTreeRoot (.list (.uint M.val) v.length)
        (.seq (v.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ := by
  have hb : basic_items_bytes EI v.deref ⦃ out =>
      bytes out.val = concatParts (v.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄ := by
    unfold basic_items_bytes
    simp only [hfix, bind_ok, ↓reduceIte, hdef]
    have h' := Libssz.Proofs.ssz_fixed_slice_to_vec.default.spec EI _ M hw hslice v.deref
      (by simpa [alloc.vec.Vec.deref] using hsz)
    simpa [alloc.vec.Vec.deref] using h'
  have hser : serializeEach (.uint M.val) (v.val.map fun x => .uint (limbsValue x.val)) =
      .ok (v.val.map fun x => uintBytes M.val (limbsValue x.val)) := by
    have h' := Libssz.Proofs.serializeEach_uint M.val (v.val.map fun x => limbsValue x.val) (by
      simp only [List.mem_map]
      rintro _ ⟨x, _, rfl⟩
      have := Libssz.Proofs.limbsValue_lt x.val
      rw [Array.length_eq] at this
      rw [hM, ← Nat.mul_assoc]; exact this)
    rw [List.map_map, List.map_map] at h'
    exact h'
  exact Vec.basic_root inst h hl HI EI hbasic (.uint M.val) rfl rfl M.val rfl _ _
    (fun x => uintBytes_size _ _) v hser hb

include hl in
/-- **`Vec<U64>`**: the `hash_tree_root` is the EthLib one for `List[uint64, len]`, for a
lawful hasher, when the `8 · len` bytes of the items fit in a `usize`. -/
theorem VecEthU64.hash_tree_root.spec (v : alloc.vec.Vec ethereum_types.uint.U64)
    (hsz : 8 * v.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint64 v.length)
        (.seq (v.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ :=
  vec_uint_root.spec inst h hl _ _ 8#usize (by rfl) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb) v hsz

include hl in
/-- **`Vec<U128>`**: the `hash_tree_root` is the EthLib one for `List[uint128, len]`, for a
lawful hasher, when the `16 · len` bytes of the items fit in a `usize`. -/
theorem VecEthU128.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.U128)
    (hsz : 16 * v.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint128 v.length)
        (.seq (v.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ :=
  vec_uint_root.spec inst h hl _ _ 16#usize (by rfl) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb) v hsz

include hl in
/-- **`Vec<U256>`**: the `hash_tree_root` is the EthLib one for `List[uint256, len]`, for a
lawful hasher, when the `32 · len` bytes of the items fit in a `usize`. -/
theorem VecEthU256.hash_tree_root.spec (v : alloc.vec.Vec primitive_types.U256)
    (hsz : 32 * v.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint256 v.length)
        (.seq (v.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ :=
  vec_uint_root.spec inst h hl _ _ 32#usize (by rfl) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb) v hsz

end Roots

/-! ## `is_basic_type` -/

/-- **`H32` is not basic**, as `byteVector 4` in EthLib. -/
theorem EthH32.is_basic_type_eq :
    ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 4).isBasic := rfl

/-- **`H64` is not basic**, as `byteVector 8` in EthLib. -/
theorem EthH64.is_basic_type_eq :
    ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 8).isBasic := rfl

/-- **`H128` is not basic**, as `byteVector 16` in EthLib. -/
theorem EthH128.is_basic_type_eq :
    primitive_types.H128.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 16).isBasic := rfl

/-- **`H160` is not basic**, as `byteVector 20` in EthLib. -/
theorem EthH160.is_basic_type_eq :
    primitive_types.H160.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 20).isBasic := rfl

/-- **`H256` is not basic**, as `byteVector 32` in EthLib. -/
theorem EthH256.is_basic_type_eq :
    primitive_types.H256.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 32).isBasic := rfl

/-- **`H264` is not basic**, as `byteVector 33` in EthLib. -/
theorem EthH264.is_basic_type_eq :
    ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 33).isBasic := rfl

/-- **`H512` is not basic**, as `byteVector 64` in EthLib. -/
theorem EthH512.is_basic_type_eq :
    primitive_types.H512.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 64).isBasic := rfl

/-- **`H520` is not basic**, as `byteVector 65` in EthLib. -/
theorem EthH520.is_basic_type_eq :
    ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 65).isBasic := rfl

/-- **`U64` is basic**, as `uint64` in EthLib. -/
theorem EthU64.is_basic_type_eq :
    ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok Desc.uint64.isBasic := rfl

/-- **`U128` is basic**, as `uint128` in EthLib. -/
theorem EthU128.is_basic_type_eq :
    primitive_types.U128.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok Desc.uint128.isBasic := rfl

/-- **`U256` is basic**, as `uint256` in EthLib. -/
theorem EthU256.is_basic_type_eq :
    primitive_types.U256.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok Desc.uint256.isBasic := rfl

/-- **`U512` is not basic**, as `byteVector 64` in EthLib. -/
theorem EthU512.is_basic_type_eq :
    primitive_types.U512.Insts.Libssz_merkleHashTreeRoot.is_basic_type =
      ok (Desc.byteVector 64).isBasic := rfl

end Libssz.Merkle
