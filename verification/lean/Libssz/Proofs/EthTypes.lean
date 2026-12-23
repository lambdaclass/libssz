module
public import Libssz.Proofs.Lists
public import Libssz.Proofs.Uint
public import Libssz.Proofs.Defaults
public import Libssz.Proofs.Vectors
@[expose] public section

/-!
# `ethereum_types`: the hashes `H32` … `H520` and the integers `U64` … `U512`

With the `ethereum_types` feature, libssz encodes and decodes the types of the crate
`ethereum-types`. A hash `Hn` is its `n` bytes: EthLib's `byteVector n`. An integer is an array
of 64-bit limbs, the least significant first (`limbsValue`): `U64`, `U128` and `U256` are
EthLib's `uint64`, `uint128` and `uint256`. SSZ has no 512-bit integer, so a `U512` is its 64
little-endian bytes: a `byteVector 64`.

The functions of `ethereum-types` that libssz calls have hand-written models
(`Libssz/EthTypesModel.lean`).

The implementations keep two default methods with a loop, which `impl_def` cannot resolve;
`scripts/resolve_loop_defaults.py` passes them a copy of the implementation without the fields
that refer to it. The theorems `*.ssz_append_fixed_slice_eq` and `*.ssz_decode_fixed_vec_eq`
prove that each such field is the default applied to the implementation itself.
`append_fixed_slice_default.spec` proves the default `ssz_append_fixed_slice` for any
implementation, which gives the encode of a slice of each type. The integers also keep the
default `ssz_write_fixed`, the in-place encode; `uint_write_fixed.spec` proves it from their
`ssz_append`.

The lists and vectors of these types decode through the default `ssz_decode_fixed_vec`:
`decode_fixed_list_default.spec` and `decode_fixed_vector.spec` give `EthX.decode_list.spec`
and `EthX.decode_vector.spec`. Their `to_ssz` is the default too (`to_ssz_default.spec`), and a
`Vec` of them goes through the default `ssz_fixed_slice_to_vec` (`vec_to_ssz_fixed_slice.spec`).
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open libssz_codec
open Libssz.Proofs

namespace Libssz.Proofs

/-! ## The loop defaults -/

/-- `i + 1` does not overflow below `usize::MAX`. -/
theorem usize_succ_ok (i : Std.Usize) (h : i.val < Usize.max) :
    ∃ z : Std.Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize
  split at this
  · rename_i z hz
    exact ⟨z, Result.match.isOk.mp hz, by simpa using this.2.1⟩
  · exfalso; apply this; simp [UScalar.inBounds]; scalar_tac
  · exact this.elim

/-- The loop of the default `ssz_append_fixed_slice` only reads `ssz_append`. -/
theorem append_fixed_slice_default_loop_congr {T : Type} (I J : encode.SszEncode T)
    (ha : I.ssz_append = J.ssz_append) (items : Slice T) :
    ∀ (n : Nat) (buf : alloc.vec.Vec Std.U8) (i : Std.Usize), items.length - i.val = n →
      encode.SszEncode.ssz_append_fixed_slice.default_loop I items buf i =
        encode.SszEncode.ssz_append_fixed_slice.default_loop J items buf i := by
  intro n
  induction n with
  | zero =>
    intro buf i hn
    rw [encode.SszEncode.ssz_append_fixed_slice.default_loop,
      encode.SszEncode.ssz_append_fixed_slice.default_loop]
    have : ¬ (i < Slice.len items) := by scalar_tac
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro buf i hn
    rw [encode.SszEncode.ssz_append_fixed_slice.default_loop,
      encode.SszEncode.ssz_append_fixed_slice.default_loop, ha]
    split
    · congr 1
      funext t
      congr 1
      funext buf1
      obtain ⟨z, hz, hzv⟩ := usize_succ_ok i (by scalar_tac)
      rw [hz, bind_ok, bind_ok]
      exact ih buf1 z (by scalar_tac)
    · rfl

/-- The default `ssz_append_fixed_slice` only reads `fixed_size` and `ssz_append`. -/
theorem append_fixed_slice_default_congr {T : Type} (I J : encode.SszEncode T)
    (hf : I.fixed_size = J.fixed_size) (ha : I.ssz_append = J.ssz_append) :
    encode.SszEncode.ssz_append_fixed_slice.default I =
      encode.SszEncode.ssz_append_fixed_slice.default J := by
  funext items buf
  unfold encode.SszEncode.ssz_append_fixed_slice.default
  rw [hf]
  have h : ∀ buf1, encode.SszEncode.ssz_append_fixed_slice.default_loop I items buf1 0#usize =
      encode.SszEncode.ssz_append_fixed_slice.default_loop J items buf1 0#usize :=
    fun buf1 => append_fixed_slice_default_loop_congr I J ha items _ buf1 0#usize rfl
  simp only [h]

/-- The loop of the default `ssz_decode_fixed_vec` only reads `from_ssz_bytes`. -/
theorem decode_fixed_vec_default_loop_congr {T : Type} (I J : decode.SszDecode T)
    (hd : I.from_ssz_bytes = J.from_ssz_bytes) (bytes : Slice Std.U8)
    (item_size count : Std.Usize) :
    ∀ (n : Nat) (result : alloc.vec.Vec T) (i : Std.Usize), count.val - i.val = n →
      decode.SszDecode.ssz_decode_fixed_vec.default_loop I bytes item_size count result i =
        decode.SszDecode.ssz_decode_fixed_vec.default_loop J bytes item_size count result i := by
  intro n
  induction n with
  | zero =>
    intro result i hn
    rw [decode.SszDecode.ssz_decode_fixed_vec.default_loop,
      decode.SszDecode.ssz_decode_fixed_vec.default_loop]
    have : ¬ (i < count) := by scalar_tac
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro result i hn
    rw [decode.SszDecode.ssz_decode_fixed_vec.default_loop,
      decode.SszDecode.ssz_decode_fixed_vec.default_loop, hd]
    split
    · congr 1; funext start; congr 1; funext i1; congr 1; funext s; congr 1; funext r
      congr 1; funext cf
      split
      · congr 1; funext result1
        obtain ⟨z, hz, hzv⟩ := usize_succ_ok i (by scalar_tac)
        rw [hz, bind_ok, bind_ok]
        exact ih result1 z (by scalar_tac)
      · rfl
    · rfl

/-- The default `ssz_decode_fixed_vec` only reads `fixed_size` and `from_ssz_bytes`. -/
theorem decode_fixed_vec_default_congr {T : Type} (I J : decode.SszDecode T)
    (hf : I.fixed_size = J.fixed_size) (hd : I.from_ssz_bytes = J.from_ssz_bytes) :
    decode.SszDecode.ssz_decode_fixed_vec.default I =
      decode.SszDecode.ssz_decode_fixed_vec.default J := by
  funext bytes
  unfold decode.SszDecode.ssz_decode_fixed_vec.default
  rw [hf]
  have h : ∀ item_size count result,
      decode.SszDecode.ssz_decode_fixed_vec.default_loop I bytes item_size count result 0#usize =
        decode.SszDecode.ssz_decode_fixed_vec.default_loop J bytes item_size count result
          0#usize :=
    fun item_size count result =>
      decode_fixed_vec_default_loop_congr I J hd bytes item_size count _ result 0#usize rfl
  simp only [h]

/-! ## Hashes: `byteVector n` -/

open Libssz.EthTypesModel in
/-- The `ssz_append` of a hash: its bytes, which EthLib's encoding of a `byteVector` is. -/
theorem hash_append.spec (N : Std.Usize) (a : Array Std.U8 N) (buf : alloc.vec.Vec Std.U8)
    (hN : N.val < 2 ^ 32) (hb : buf.length + N.val ≤ Usize.max) :
    (do let s ← as_bytes a; alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s) ⦃ buf' =>
      ∃ enc, serialize (.byteVector N.val) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  simp only [as_bytes, bind_ok, Array.to_slice]
  step as ⟨ buf', hbuf' ⟩
  exact ⟨bytes a.val, ArrayU8N.serialize_eq N a hN, by rw [hbuf', bytes_append, Slice.from_val]⟩

open Libssz.EthTypesModel in
/-- The `ssz_write_fixed` of a hash: its bytes, written over `out`. -/
theorem hash_write_fixed.spec (N : Std.Usize) (a : Array Std.U8 N) (out : Slice Std.U8)
    (hN : N.val < 2 ^ 32) (h : out.length = N.val) :
    (do let s ← as_bytes a; core.slice.Slice.copy_from_slice core.marker.CopyU8 out s)
      ⦃ out' => ∃ enc, serialize (.byteVector N.val) (.bytes (bytes a.val)) = .ok enc ∧
        bytes out'.val = enc ⦄ := by
  simp only [as_bytes, bind_ok, Array.to_slice]
  step as ⟨ out', hout' ⟩
  rw [ArrayU8N.serialize_eq N a hN, hout', Slice.from_val]

open Libssz.EthTypesModel in
/-- The `from_ssz_bytes` of a hash: the bytes if there are `N` of them, as EthLib decodes a
`byteVector N`. -/
theorem hash_decode.spec (N : Std.Usize) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    (do
      let i := Slice.len s
      if i != N then
        let i1 := Slice.len s
        ok (core.result.Result.Err (error.DecodeError.InvalidFixedLength N i1))
      else
        let h ← from_slice N s
        ok (core.result.Result.Ok h)) ⦃ r =>
      Agrees (fun a : Array Std.U8 N => .bytes (bytes a.val)) r
        (deserialize (.byteVector N.val) (bytes s.val)) ⦄ := by
  have hlen := Slice.len_val s
  have hlt : ¬ (2 ^ (8 * bytesPerOffset) ≤ (↑s : List Std.U8).length) := by
    norm_num [bytesPerOffset]; exact hs
  dsimp only
  split
  · rename_i hne
    have h1 : s.length ≠ N.val := by simp at hne; scalar_tac
    have hd : deserialize (.byteVector N.val) (bytes s.val) = .error (.scope N.val s.length) := by
      simp only [deserialize, bytes_size]
      simp [h1, hlt]; rfl
    rw [WP.spec_ok, hd, Agrees, ← hlen]
    exact ErrMatch.fixedLength N s.len
  · rename_i heq
    have h1 : s.length = N.val := by simp at heq; scalar_tac
    simp only [from_slice, h1, ↓reduceDIte, bind_ok, WP.spec_ok]
    have hd : deserialize (.byteVector N.val) (bytes s.val) = .ok (.bytes (bytes s.val)) := by
      simp only [deserialize, bytes_size]
      have hltN : ¬ (2 ^ (8 * bytesPerOffset) ≤ N.val) := by rw [← h1]; exact hlt
      simp [h1, hltN]; rfl
    rw [hd, Agrees, Array.make_val]

/-! ## Integers: limbs of 64 bits -/

/-- The value of 64-bit limbs, the least significant first. -/
def limbsValue (l : List Std.U64) : Nat := l.foldr (fun w acc => w.val + 2 ^ 64 * acc) 0

theorem limbsValue_lt (l : List Std.U64) : limbsValue l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp [limbsValue]
  | cons w l ih =>
    simp only [limbsValue, List.foldr_cons] at ih ⊢
    have hw : w.val < 2 ^ 64 := by scalar_tac
    rw [List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    generalize 2 ^ (64 * l.length) = P at ih ⊢
    generalize List.foldr (fun w acc => w.val + 2 ^ 64 * acc) 0 l = v at ih ⊢
    omega

/-- `leValue` of two lists one after the other. -/
theorem leValue_append (a b : List Std.U8) :
    leValue UScalar.val (a ++ b) = leValue UScalar.val a + 256 ^ a.length * leValue UScalar.val b := by
  induction a with
  | nil => simp [leValue]
  | cons x a ih =>
    simp only [leValue, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, pow_succ]; ring

/-- The 8 bytes of a limb read back in little endian: the limb. -/
theorem leValue_limbBytes (w : Std.U64) :
    leValue UScalar.val (Libssz.EthTypesModel.limbBytes w) = w.val := by
  have h := core.num.U64.to_le_bytes.step_spec w
  simp only [lift, WP.spec_ok] at h
  have hl : (Libssz.EthTypesModel.limbBytes w).length = 8 := by
    simp [Libssz.EthTypesModel.limbBytes]
  rw [← readUint_bytes, hl, Libssz.EthTypesModel.limbBytes, h,
    bytes_toLEBytes 8 w.bv (by rfl), readUint_uintBytes 8 _ (by have := w.hBounds; simpa using this)]
  rfl

/-- The bytes of `to_little_endian`, read back: the value of the limbs. -/
theorem leValue_flatMap_limbBytes (l : List Std.U64) :
    leValue UScalar.val (l.flatMap Libssz.EthTypesModel.limbBytes) = limbsValue l := by
  induction l with
  | nil => simp [leValue, limbsValue]
  | cons w l ih =>
    rw [List.flatMap_cons, leValue_append, ih, leValue_limbBytes]
    have hl : (Libssz.EthTypesModel.limbBytes w).length = 8 := by
      simp [Libssz.EthTypesModel.limbBytes]
    simp only [hl, limbsValue, List.foldr_cons]
    norm_num

/-- The bytes of `to_little_endian`: the value of the limbs, in `8 · K` little-endian bytes. -/
theorem bytes_flatMap_limbBytes (l : List Std.U64) :
    bytes (l.flatMap Libssz.EthTypesModel.limbBytes) = uintBytes (8 * l.length) (limbsValue l) := by
  have h := uintBytes_readUint (bytes (l.flatMap Libssz.EthTypesModel.limbBytes))
  rw [bytes_size, Libssz.EthTypesModel.flatMap_limbBytes_length] at h
  have hr := readUint_bytes (l.flatMap Libssz.EthTypesModel.limbBytes)
  rw [Libssz.EthTypesModel.flatMap_limbBytes_length, leValue_flatMap_limbBytes] at hr
  rw [hr] at h
  exact h.symm

open Libssz.EthTypesModel in
/-- The `ssz_append` of an integer: the `8 · K` little-endian bytes of its value. -/
theorem uint_append.spec {K : Std.Usize} (M : Std.Usize) (hM : M.val = 8 * K.val)
    (x : Array Std.U64 K) (buf : alloc.vec.Vec Std.U8) (hb : buf.length + M.val ≤ Usize.max) :
    (do
      let a ← to_little_endian M hM x
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s) ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ uintBytes M.val (limbsValue x.val) ⦄ := by
  simp only [to_little_endian, lift, bind_ok, Array.to_slice]
  step as ⟨ buf', hbuf' ⟩
  rw [hbuf', bytes_append, Slice.from_val, Array.make_val, bytes_flatMap_limbBytes,
    Array.length_eq, hM]

/-- A window of 8 bytes inside the list: those bytes. -/
theorem window_val (l : List Std.U8) (i : Nat) (h : 8 * i + 8 ≤ l.length) :
    (Libssz.EthTypesModel.window l i).val = (l.drop (8 * i)).take 8 := by
  simp only [Libssz.EthTypesModel.window, Array.make_val]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- The limb that `from_le_bytes` reads: the little-endian value of the bytes. -/
theorem from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leValue UScalar.val a.val := by
  have h := core.num.U64.from_le_bytes.step_spec a
  simp only [lift, WP.spec_ok] at h
  have : (core.num.U64.from_le_bytes a).val = (core.num.U64.from_le_bytes a).bv.toNat := rfl
  rw [this, h, BitVec.toNat_cast, toNat_fromLEBytes, leValue_map]
  rfl

/-- The limbs that `from_little_endian` reads from `8 · K` bytes: their little-endian value. -/
theorem limbsValue_ofFn_window (K : Nat) (l : List Std.U8) (h : l.length = 8 * K) :
    limbsValue (List.ofFn (n := K) fun i =>
      core.num.U64.from_le_bytes (Libssz.EthTypesModel.window l i.val)) = leValue UScalar.val l := by
  induction K generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [limbsValue, leValue]
  | succ K ih =>
    rw [List.ofFn_succ]
    have htl : (List.ofFn (n := K) fun i : Fin K =>
        core.num.U64.from_le_bytes (Libssz.EthTypesModel.window l (i.succ).val)) =
        List.ofFn (n := K) fun i : Fin K =>
          core.num.U64.from_le_bytes (Libssz.EthTypesModel.window (l.drop 8) i.val) := by
      congr 1; funext i
      congr 1
      apply Aeneas.Std.Array.ext
      rw [window_val _ _ (by simp [Fin.val_succ]; omega), window_val _ _ (by simp; omega)]
      simp [Fin.val_succ, List.drop_drop, Nat.mul_add, Nat.add_comm]
    simp only [limbsValue, List.foldr_cons] at ih ⊢
    rw [htl, ih (l.drop 8) (by simp; omega), from_le_bytes_val, window_val _ _ (by simp; omega)]
    conv_rhs => rw [← List.take_append_drop 8 l, leValue_append]
    simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, List.length_take]
    rw [Nat.min_eq_left (by omega)]
    norm_num

open Libssz.EthTypesModel in
/-- The `from_ssz_bytes` of an integer of `K` limbs: as EthLib decodes an integer of `8 · K`
bytes (`uint (8 · K)`). -/
theorem uint_decode.spec (K N : Std.Usize) (hN : N.val = 8 * K.val) (s : Slice Std.U8) :
    (do
      let i := Slice.len s
      if i != N then
        let i1 := Slice.len s
        ok (core.result.Result.Err (error.DecodeError.InvalidFixedLength N i1))
      else
        let u ← from_little_endian K s
        ok (core.result.Result.Ok u)) ⦃ r =>
      Agrees (fun x : Array Std.U64 K => .uint (limbsValue x.val)) r
        (deserialize (.uint N.val) (bytes s.val)) ⦄ := by
  dsimp only
  split
  · rename_i hne
    have h1 : s.length ≠ N.val := by simp at hne; scalar_tac
    rw [WP.spec_ok]
    exact uint_err_agrees _ N s h1
  · rename_i heq
    have h1 : s.length = N.val := by simp at heq; scalar_tac
    have hle : s.length ≤ 8 * K.val := by omega
    simp only [from_little_endian, hle, ↓reduceIte, bind_ok, WP.spec_ok]
    have hd : deserialize (.uint N.val) (bytes s.val) =
        .ok (.uint (readUint (bytes s.val) 0 N.val)) := by
      simp [deserialize, h1]; rfl
    rw [hd, Agrees, Array.make_val, ← h1, readUint_bytes,
      limbsValue_ofFn_window K.val s.val (by rw [← hN, ← h1])]

open Libssz.EthTypesModel in
/-- The `from_ssz_bytes` of `U512`: its 64 little-endian bytes, as EthLib decodes a
`byteVector 64`. -/
theorem uint512_decode.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    (do
      let i := Slice.len s
      if i != 64#usize then
        let i1 := Slice.len s
        ok (core.result.Result.Err (error.DecodeError.InvalidFixedLength 64#usize i1))
      else
        let u ← from_little_endian 8#usize s
        ok (core.result.Result.Ok u)) ⦃ r =>
      Agrees (fun x : Array Std.U64 8#usize => .bytes (uintBytes 64 (limbsValue x.val))) r
        (deserialize (.byteVector 64) (bytes s.val)) ⦄ := by
  have hlen := Slice.len_val s
  dsimp only
  split
  · rename_i hne
    have h1 : s.length ≠ 64 := by simp at hne; scalar_tac
    have hlt : ¬ (2 ^ (8 * bytesPerOffset) ≤ (↑s : List Std.U8).length) := by
      norm_num [bytesPerOffset]; exact hs
    have hd : deserialize (.byteVector 64) (bytes s.val) = .error (.scope 64 s.length) := by
      simp only [deserialize, bytes_size]
      simp [h1, hlt]; rfl
    rw [WP.spec_ok, hd, Agrees, ← hlen]
    exact ErrMatch.fixedLength 64#usize s.len
  · rename_i heq
    have h1 : s.length = 64 := by simp at heq; scalar_tac
    have hle : s.length ≤ 8 * (8#usize : Std.Usize).val := by simp [h1]
    simp only [from_little_endian, hle, ↓reduceIte, bind_ok, WP.spec_ok]
    have hd : deserialize (.byteVector 64) (bytes s.val) = .ok (.bytes (bytes s.val)) := by
      simp only [deserialize, bytes_size]
      simp [h1, bytesPerOffset]; rfl
    rw [hd, Agrees, Array.make_val,
      limbsValue_ofFn_window (8#usize : Std.Usize).val s.val (by simp [h1]), ← readUint_bytes]
    have h := uintBytes_readUint (bytes s.val)
    rw [bytes_size] at h
    have h1' : (s.val : List Std.U8).length = 64 := h1
    rw [h1'] at h
    rw [h1', h]

/-- EthLib's encoding of the value of `K` limbs as an integer of `8 · K` bytes: its
little-endian bytes. -/
theorem uint_serialize_eq {K : Std.Usize} (M : Std.Usize) (hM : M.val = 8 * K.val)
    (x : Array Std.U64 K) :
    serialize (.uint M.val) (.uint (limbsValue x.val)) =
      .ok (uintBytes M.val (limbsValue x.val)) := by
  have hlt := limbsValue_lt x.val
  rw [Array.length_eq] at hlt
  have hfit : limbsValue x.val < 2 ^ (8 * M.val) := by rw [hM, ← Nat.mul_assoc]; exact hlt
  simp [serialize, uintFits, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hfit]

/-- EthLib's encoding of the 64 little-endian bytes of a `U512` as a `byteVector 64`: those
bytes. -/
theorem uint512_serialize_eq (x : Array Std.U64 8#usize) :
    serialize (.byteVector 64) (.bytes (uintBytes 64 (limbsValue x.val))) =
      .ok (uintBytes 64 (limbsValue x.val)) := by
  have ha := ArrayU8N.serialize_eq 64#usize
    (Array.make 64#usize (x.val.flatMap Libssz.EthTypesModel.limbBytes)
      (by rw [Libssz.EthTypesModel.flatMap_limbBytes_length, Array.length_eq]; rfl)) (by norm_num)
  rw [Array.make_val, bytes_flatMap_limbBytes, Array.length_eq] at ha
  exact ha

/-- The `ssz_append` of an integer of `K` limbs: EthLib's encoding of an integer of `8 · K`
bytes (`uint (8 · K)`). -/
theorem uint_append_serialize.spec {K : Std.Usize} (M : Std.Usize) (hM : M.val = 8 * K.val)
    (x : Array Std.U64 K) (buf : alloc.vec.Vec Std.U8) (hb : buf.length + M.val ≤ Usize.max) :
    (do
      let a ← Libssz.EthTypesModel.to_little_endian M hM x
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s) ⦃ buf' =>
      ∃ enc, serialize (.uint M.val) (.uint (limbsValue x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  WP.spec_mono (uint_append.spec M hM x buf hb)
    (fun _ h => ⟨_, uint_serialize_eq M hM x, h⟩)

/-- The `ssz_append` of `U512`: its 64 little-endian bytes, EthLib's encoding of a
`byteVector 64`. -/
theorem uint512_append.spec (x : Array Std.U64 8#usize) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 64 ≤ Usize.max) :
    (do
      let a ← Libssz.EthTypesModel.to_little_endian 64#usize (by rfl) x
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s) ⦃ buf' =>
      ∃ enc, serialize (.byteVector 64) (.bytes (uintBytes 64 (limbsValue x.val))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  WP.spec_mono (uint_append.spec 64#usize (by rfl) x buf hb)
    (fun _ h => ⟨_, uint512_serialize_eq x, h⟩)

/-- The default `ssz_write_fixed` of an integer whose `ssz_append` is that of `limbs`: `out`, of
`8 · K` bytes, becomes the little-endian bytes of their value. -/
theorem uint_write_fixed.spec {T : Type} (I : encode.SszEncode T) {K : Std.Usize}
    (M : Std.Usize) (hM : M.val = 8 * K.val) (x : T) (limbs : Array Std.U64 K)
    -- the `ssz_append` of `x` appends the `to_little_endian` of `limbs`
    (happ : ∀ buf, I.ssz_append x buf = (do
      let a ← Libssz.EthTypesModel.to_little_endian M hM limbs
      let s ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s))
    -- the length `copy_from_slice` needs
    (out : Slice Std.U8) (hout : out.length = M.val) :
    encode.SszEncode.ssz_write_fixed.default I x out ⦃ out' =>
      bytes out'.val = uintBytes M.val (limbsValue limbs.val) ⦄ := by
  refine ssz_write_fixed.default.spec I _ x out (fun b hb => ?_) (by rw [uintBytes_size, hout])
  rw [happ]
  apply WP.spec_mono (uint_append.spec M hM limbs b (by simp [hb]; scalar_tac))
  intro b' h
  simpa [hb, bytes] using h

/-- The loop of the default `ssz_append_fixed_slice`: the encodings of the items from `i` on,
one after the other, if each item encodes to `w` bytes. -/
theorem append_fixed_slice_default_loop.spec {T : Type} (I : encode.SszEncode T) (w : Nat)
    (encOf : T → Bytes) (henc : ∀ x, (encOf x).size = w)
    (happ : ∀ x (buf : alloc.vec.Vec Std.U8), buf.length + w ≤ Usize.max →
      I.ssz_append x buf ⦃ buf' => bytes buf'.val = bytes buf.val ++ encOf x ⦄)
    (items : Slice T) :
    ∀ (n : Nat) (buf : alloc.vec.Vec Std.U8) (i : Std.Usize), items.length - i.val = n →
      buf.length + w * n ≤ Usize.max →
      encode.SszEncode.ssz_append_fixed_slice.default_loop I items buf i ⦃ buf' =>
        bytes buf'.val = bytes buf.val ++ concatParts ((items.val.drop i.val).map encOf) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro buf i hn _
    rw [encode.SszEncode.ssz_append_fixed_slice.default_loop]
    have : ¬ (i < Slice.len items) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have hd : items.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [hd, concatParts]
  | succ n ih =>
    intro buf i hn hb
    rw [encode.SszEncode.ssz_append_fixed_slice.default_loop]
    have hi : i < Slice.len items := by scalar_tac
    simp only [hi, ↓reduceIte]
    step as ⟨ t, ht ⟩
    step with happ t buf (by rw [Nat.mul_succ] at hb; omega) as ⟨ buf1, hbuf1 ⟩
    obtain ⟨z, hz, hzv⟩ := usize_succ_ok i (by scalar_tac)
    rw [hz, bind_ok]
    have hlen1 : buf1.length = buf.length + w := by
      have h := congrArg Array.size hbuf1
      simp only [bytes_size, Array.size_append, henc] at h
      exact h
    apply WP.spec_mono (ih buf1 z (by scalar_tac) (by rw [hlen1, Nat.mul_succ] at *; omega))
    intro buf' h
    rw [h, hbuf1, Array.append_assoc]
    congr 1
    have hil : i.val < items.val.length := by scalar_tac
    rw [hzv, List.drop_eq_getElem_cons hil, List.map_cons, concatParts, ht]

/-- **The default `ssz_append_fixed_slice`**, for any implementation whose items each encode to
`w = fixed_size` bytes: the encodings of the items, one after the other. -/
theorem append_fixed_slice_default.spec {T : Type} (I : encode.SszEncode T) (w : Std.Usize)
    (hsize : I.fixed_size = ok w) (encOf : T → Bytes) (henc : ∀ x, (encOf x).size = w.val)
    (happ : ∀ x (buf : alloc.vec.Vec Std.U8), buf.length + w.val ≤ Usize.max →
      I.ssz_append x buf ⦃ buf' => bytes buf'.val = bytes buf.val ++ encOf x ⦄)
    (items : Slice T) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + w.val * items.length ≤ Usize.max) :
    encode.SszEncode.ssz_append_fixed_slice.default I items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map encOf) ⦄ := by
  unfold encode.SszEncode.ssz_append_fixed_slice.default
  rw [hsize, bind_ok]
  step as ⟨ i2, hi2 ⟩
  simp only [alloc.vec.Vec.reserve, bind_ok]
  have h := append_fixed_slice_default_loop.spec I w.val encOf henc happ items _ buf 0#usize rfl
    (by simpa using hb)
  simpa using h

open Libssz.EthTypesModel in
/-- The `ssz_append` of a hash appends its bytes. -/
theorem hash_append_bytes.spec (N : Std.Usize) (a : Array Std.U8 N) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + N.val ≤ Usize.max) :
    (do let s ← as_bytes a; alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s) ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ bytes a.val ⦄ := by
  simp only [as_bytes, bind_ok, Array.to_slice]
  step as ⟨ buf', hbuf' ⟩
  rw [hbuf', bytes_append, Slice.from_val]

/-! ## The hashes -/

/-- **Encode `H32`** against `byteVector 4`. -/
theorem EthH32.ssz_append.spec (a : ethereum_types.hash.H32) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 4 ≤ Usize.max) :
    ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 4) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.ssz_append ethereum_types.hash.H32.as_bytes
  exact hash_append.spec 4#usize a buf (by decide) hb

/-- **In-place encode `H32`** (`ssz_write_fixed`): overwrites `out`, of length 4, with the
encoding. -/
theorem EthH32.ssz_write_fixed.spec (a : ethereum_types.hash.H32) (out : Slice Std.U8) (h : out.length = 4) :
    ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 4) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.ssz_write_fixed ethereum_types.hash.H32.as_bytes
  exact hash_write_fixed.spec 4#usize a out (by decide) h

/-- **Decode `H32`** against `byteVector 4`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH32.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : ethereum_types.hash.H32 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 4) (bytes s.val)) ⦄ := by
  unfold ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H32.from_slice
  exact hash_decode.spec 4#usize s hs

/-- **Encode `H64`** against `byteVector 8`. -/
theorem EthH64.ssz_append.spec (a : ethereum_types.hash.H64) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 8 ≤ Usize.max) :
    ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 8) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.ssz_append ethereum_types.hash.H64.as_bytes
  exact hash_append.spec 8#usize a buf (by decide) hb

/-- **In-place encode `H64`** (`ssz_write_fixed`): overwrites `out`, of length 8, with the
encoding. -/
theorem EthH64.ssz_write_fixed.spec (a : ethereum_types.hash.H64) (out : Slice Std.U8) (h : out.length = 8) :
    ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 8) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.ssz_write_fixed ethereum_types.hash.H64.as_bytes
  exact hash_write_fixed.spec 8#usize a out (by decide) h

/-- **Decode `H64`** against `byteVector 8`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH64.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : ethereum_types.hash.H64 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 8) (bytes s.val)) ⦄ := by
  unfold ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H64.from_slice
  exact hash_decode.spec 8#usize s hs

/-- **Encode `H128`** against `byteVector 16`. -/
theorem EthH128.ssz_append.spec (a : primitive_types.H128) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 16 ≤ Usize.max) :
    primitive_types.H128.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 16) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.H128.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.H128.as_bytes
  exact hash_append.spec 16#usize a buf (by decide) hb

/-- **In-place encode `H128`** (`ssz_write_fixed`): overwrites `out`, of length 16, with the
encoding. -/
theorem EthH128.ssz_write_fixed.spec (a : primitive_types.H128) (out : Slice Std.U8) (h : out.length = 16) :
    primitive_types.H128.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 16) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold primitive_types.H128.Insts.LibsszEncodeSszEncode.ssz_write_fixed primitive_types.H128.as_bytes
  exact hash_write_fixed.spec 16#usize a out (by decide) h

/-- **Decode `H128`** against `byteVector 16`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH128.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    primitive_types.H128.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : primitive_types.H128 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 16) (bytes s.val)) ⦄ := by
  unfold primitive_types.H128.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H128.from_slice
  exact hash_decode.spec 16#usize s hs

/-- **Encode `H160`** against `byteVector 20`. -/
theorem EthH160.ssz_append.spec (a : primitive_types.H160) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 20 ≤ Usize.max) :
    primitive_types.H160.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 20) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.H160.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.H160.as_bytes
  exact hash_append.spec 20#usize a buf (by decide) hb

/-- **In-place encode `H160`** (`ssz_write_fixed`): overwrites `out`, of length 20, with the
encoding. -/
theorem EthH160.ssz_write_fixed.spec (a : primitive_types.H160) (out : Slice Std.U8) (h : out.length = 20) :
    primitive_types.H160.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 20) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold primitive_types.H160.Insts.LibsszEncodeSszEncode.ssz_write_fixed primitive_types.H160.as_bytes
  exact hash_write_fixed.spec 20#usize a out (by decide) h

/-- **Decode `H160`** against `byteVector 20`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH160.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    primitive_types.H160.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : primitive_types.H160 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 20) (bytes s.val)) ⦄ := by
  unfold primitive_types.H160.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H160.from_slice
  exact hash_decode.spec 20#usize s hs

/-- **Encode `H256`** against `byteVector 32`. -/
theorem EthH256.ssz_append.spec (a : primitive_types.H256) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 32 ≤ Usize.max) :
    primitive_types.H256.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 32) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.H256.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.H256.as_bytes
  exact hash_append.spec 32#usize a buf (by decide) hb

/-- **In-place encode `H256`** (`ssz_write_fixed`): overwrites `out`, of length 32, with the
encoding. -/
theorem EthH256.ssz_write_fixed.spec (a : primitive_types.H256) (out : Slice Std.U8) (h : out.length = 32) :
    primitive_types.H256.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 32) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold primitive_types.H256.Insts.LibsszEncodeSszEncode.ssz_write_fixed primitive_types.H256.as_bytes
  exact hash_write_fixed.spec 32#usize a out (by decide) h

/-- **Decode `H256`** against `byteVector 32`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH256.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    primitive_types.H256.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : primitive_types.H256 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 32) (bytes s.val)) ⦄ := by
  unfold primitive_types.H256.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H256.from_slice
  exact hash_decode.spec 32#usize s hs

/-- **Encode `H264`** against `byteVector 33`. -/
theorem EthH264.ssz_append.spec (a : ethereum_types.hash.H264) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 33 ≤ Usize.max) :
    ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 33) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.ssz_append ethereum_types.hash.H264.as_bytes
  exact hash_append.spec 33#usize a buf (by decide) hb

/-- **In-place encode `H264`** (`ssz_write_fixed`): overwrites `out`, of length 33, with the
encoding. -/
theorem EthH264.ssz_write_fixed.spec (a : ethereum_types.hash.H264) (out : Slice Std.U8) (h : out.length = 33) :
    ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 33) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.ssz_write_fixed ethereum_types.hash.H264.as_bytes
  exact hash_write_fixed.spec 33#usize a out (by decide) h

/-- **Decode `H264`** against `byteVector 33`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH264.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : ethereum_types.hash.H264 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 33) (bytes s.val)) ⦄ := by
  unfold ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H264.from_slice
  exact hash_decode.spec 33#usize s hs

/-- **Encode `H512`** against `byteVector 64`. -/
theorem EthH512.ssz_append.spec (a : primitive_types.H512) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 64 ≤ Usize.max) :
    primitive_types.H512.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 64) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.H512.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.H512.as_bytes
  exact hash_append.spec 64#usize a buf (by decide) hb

/-- **In-place encode `H512`** (`ssz_write_fixed`): overwrites `out`, of length 64, with the
encoding. -/
theorem EthH512.ssz_write_fixed.spec (a : primitive_types.H512) (out : Slice Std.U8) (h : out.length = 64) :
    primitive_types.H512.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 64) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold primitive_types.H512.Insts.LibsszEncodeSszEncode.ssz_write_fixed primitive_types.H512.as_bytes
  exact hash_write_fixed.spec 64#usize a out (by decide) h

/-- **Decode `H512`** against `byteVector 64`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH512.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    primitive_types.H512.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : primitive_types.H512 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 64) (bytes s.val)) ⦄ := by
  unfold primitive_types.H512.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H512.from_slice
  exact hash_decode.spec 64#usize s hs

/-- **Encode `H520`** against `byteVector 65`. -/
theorem EthH520.ssz_append.spec (a : ethereum_types.hash.H520) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 65 ≤ Usize.max) :
    ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.ssz_append a buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 65) (.bytes (bytes a.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.ssz_append ethereum_types.hash.H520.as_bytes
  exact hash_append.spec 65#usize a buf (by decide) hb

/-- **In-place encode `H520`** (`ssz_write_fixed`): overwrites `out`, of length 65, with the
encoding. -/
theorem EthH520.ssz_write_fixed.spec (a : ethereum_types.hash.H520) (out : Slice Std.U8) (h : out.length = 65) :
    ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.ssz_write_fixed a out ⦃ out' =>
      ∃ enc, serialize (.byteVector 65) (.bytes (bytes a.val)) = .ok enc ∧ bytes out'.val = enc ⦄ := by
  unfold ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.ssz_write_fixed ethereum_types.hash.H520.as_bytes
  exact hash_write_fixed.spec 65#usize a out (by decide) h

/-- **Decode `H520`** against `byteVector 65`, for inputs under 2³² bytes; on longer inputs
both reject, EthLib with `offsetOverflow`. -/
theorem EthH520.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun a : ethereum_types.hash.H520 => .bytes (bytes a.val)) r
        (deserialize (.byteVector 65) (bytes s.val)) ⦄ := by
  unfold ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H520.from_slice
  exact hash_decode.spec 65#usize s hs

/-! ## The integers -/

/-- **Encode `U64`** against `uint64`. -/
theorem EthU64.ssz_append.spec (x : ethereum_types.uint.U64) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 8 ≤ Usize.max) :
    ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode.ssz_append x buf ⦃ buf' =>
      ∃ enc, serialize Desc.uint64 (.uint (limbsValue x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode.ssz_append ethereum_types.uint.U64.to_little_endian
  exact uint_append_serialize.spec 8#usize (by rfl) x buf hb

/-- **In-place encode `U64`** (`ssz_write_fixed`, the default): overwrites `out`, of length
8, with the encoding as a `uint64`. -/
theorem EthU64.ssz_write_fixed.spec (x : ethereum_types.uint.U64) (out : Slice Std.U8) (h : out.length = 8) :
    ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out ⦃ out' =>
      ∃ enc, serialize Desc.uint64 (.uint (limbsValue x.val)) = .ok enc ∧ bytes out'.val = enc ⦄ :=
  WP.spec_mono
    (uint_write_fixed.spec ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode 8#usize (by rfl) x x
      (fun _ => rfl) out h)
    (fun _ h' => ⟨_, uint_serialize_eq 8#usize (by rfl) x, h'⟩)

/-- **Decode `U64`** against `uint64`. -/
theorem EthU64.from_ssz_bytes.spec (s : Slice Std.U8) :
    ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun x : ethereum_types.uint.U64 => .uint (limbsValue x.val)) r (deserialize Desc.uint64 (bytes s.val)) ⦄ := by
  unfold ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.uint.U64.from_little_endian
  exact uint_decode.spec 1#usize 8#usize (by rfl) s

/-- **Encode `U128`** against `uint128`. -/
theorem EthU128.ssz_append.spec (x : primitive_types.U128) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 16 ≤ Usize.max) :
    primitive_types.U128.Insts.LibsszEncodeSszEncode.ssz_append x buf ⦃ buf' =>
      ∃ enc, serialize Desc.uint128 (.uint (limbsValue x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.U128.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.U128.to_little_endian
  exact uint_append_serialize.spec 16#usize (by rfl) x buf hb

/-- **In-place encode `U128`** (`ssz_write_fixed`, the default): overwrites `out`, of length
16, with the encoding as a `uint128`. -/
theorem EthU128.ssz_write_fixed.spec (x : primitive_types.U128) (out : Slice Std.U8) (h : out.length = 16) :
    primitive_types.U128.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out ⦃ out' =>
      ∃ enc, serialize Desc.uint128 (.uint (limbsValue x.val)) = .ok enc ∧ bytes out'.val = enc ⦄ :=
  WP.spec_mono
    (uint_write_fixed.spec primitive_types.U128.Insts.LibsszEncodeSszEncode 16#usize (by rfl) x x
      (fun _ => rfl) out h)
    (fun _ h' => ⟨_, uint_serialize_eq 16#usize (by rfl) x, h'⟩)

/-- **Decode `U128`** against `uint128`. -/
theorem EthU128.from_ssz_bytes.spec (s : Slice Std.U8) :
    primitive_types.U128.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun x : primitive_types.U128 => .uint (limbsValue x.val)) r (deserialize Desc.uint128 (bytes s.val)) ⦄ := by
  unfold primitive_types.U128.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.U128.from_little_endian
  exact uint_decode.spec 2#usize 16#usize (by rfl) s

/-- **Encode `U256`** against `uint256`. -/
theorem EthU256.ssz_append.spec (x : primitive_types.U256) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 32 ≤ Usize.max) :
    primitive_types.U256.Insts.LibsszEncodeSszEncode.ssz_append x buf ⦃ buf' =>
      ∃ enc, serialize Desc.uint256 (.uint (limbsValue x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.U256.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.U256.to_little_endian
  exact uint_append_serialize.spec 32#usize (by rfl) x buf hb

/-- **In-place encode `U256`** (`ssz_write_fixed`, the default): overwrites `out`, of length
32, with the encoding as a `uint256`. -/
theorem EthU256.ssz_write_fixed.spec (x : primitive_types.U256) (out : Slice Std.U8) (h : out.length = 32) :
    primitive_types.U256.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out ⦃ out' =>
      ∃ enc, serialize Desc.uint256 (.uint (limbsValue x.val)) = .ok enc ∧ bytes out'.val = enc ⦄ :=
  WP.spec_mono
    (uint_write_fixed.spec primitive_types.U256.Insts.LibsszEncodeSszEncode 32#usize (by rfl) x x
      (fun _ => rfl) out h)
    (fun _ h' => ⟨_, uint_serialize_eq 32#usize (by rfl) x, h'⟩)

/-- **Decode `U256`** against `uint256`. -/
theorem EthU256.from_ssz_bytes.spec (s : Slice Std.U8) :
    primitive_types.U256.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun x : primitive_types.U256 => .uint (limbsValue x.val)) r (deserialize Desc.uint256 (bytes s.val)) ⦄ := by
  unfold primitive_types.U256.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.U256.from_little_endian
  exact uint_decode.spec 4#usize 32#usize (by rfl) s

/-- **Encode `U512`** against `byteVector 64`: the 64 little-endian bytes of its value. -/
theorem EthU512.ssz_append.spec (x : primitive_types.U512) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 64 ≤ Usize.max) :
    primitive_types.U512.Insts.LibsszEncodeSszEncode.ssz_append x buf ⦃ buf' =>
      ∃ enc, serialize (.byteVector 64) (.bytes (uintBytes 64 (limbsValue x.val))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold primitive_types.U512.Insts.LibsszEncodeSszEncode.ssz_append primitive_types.U512.to_little_endian
  exact uint512_append.spec x buf hb

/-- **In-place encode `U512`** (`ssz_write_fixed`, the default): overwrites `out`, of length
64, with its 64 little-endian bytes, the encoding as a `byteVector 64`. -/
theorem EthU512.ssz_write_fixed.spec (x : primitive_types.U512) (out : Slice Std.U8) (h : out.length = 64) :
    primitive_types.U512.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out ⦃ out' =>
      ∃ enc, serialize (.byteVector 64) (.bytes (uintBytes 64 (limbsValue x.val))) = .ok enc ∧ bytes out'.val = enc ⦄ :=
  WP.spec_mono
    (uint_write_fixed.spec primitive_types.U512.Insts.LibsszEncodeSszEncode 64#usize (by rfl) x x
      (fun _ => rfl) out h)
    (fun _ h' => ⟨_, uint512_serialize_eq x, h'⟩)

/-- **Decode `U512`** against `byteVector 64`: the 64 little-endian bytes of its value, for
inputs under 2³² bytes; on longer inputs both reject, EthLib with `offsetOverflow`. -/
theorem EthU512.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    primitive_types.U512.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees (fun x : primitive_types.U512 => .bytes (uintBytes 64 (limbsValue x.val))) r
        (deserialize (.byteVector 64) (bytes s.val)) ⦄ := by
  unfold primitive_types.U512.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.U512.from_little_endian
  exact uint512_decode.spec s hs

/-! ## The loop defaults, resolved -/

/-- The `ssz_append_fixed_slice` of `H32` is the default applied to its implementation. -/
theorem EthH32.ssz_append_fixed_slice_eq :
    ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H32` is the default applied to its implementation. -/
theorem EthH32.ssz_decode_fixed_vec_eq :
    ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H64` is the default applied to its implementation. -/
theorem EthH64.ssz_append_fixed_slice_eq :
    ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H64` is the default applied to its implementation. -/
theorem EthH64.ssz_decode_fixed_vec_eq :
    ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H128` is the default applied to its implementation. -/
theorem EthH128.ssz_append_fixed_slice_eq :
    primitive_types.H128.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.H128.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H128` is the default applied to its implementation. -/
theorem EthH128.ssz_decode_fixed_vec_eq :
    primitive_types.H128.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.H128.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H160` is the default applied to its implementation. -/
theorem EthH160.ssz_append_fixed_slice_eq :
    primitive_types.H160.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.H160.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H160` is the default applied to its implementation. -/
theorem EthH160.ssz_decode_fixed_vec_eq :
    primitive_types.H160.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.H160.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H256` is the default applied to its implementation. -/
theorem EthH256.ssz_append_fixed_slice_eq :
    primitive_types.H256.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.H256.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H256` is the default applied to its implementation. -/
theorem EthH256.ssz_decode_fixed_vec_eq :
    primitive_types.H256.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.H256.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H264` is the default applied to its implementation. -/
theorem EthH264.ssz_append_fixed_slice_eq :
    ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H264` is the default applied to its implementation. -/
theorem EthH264.ssz_decode_fixed_vec_eq :
    ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H512` is the default applied to its implementation. -/
theorem EthH512.ssz_append_fixed_slice_eq :
    primitive_types.H512.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.H512.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H512` is the default applied to its implementation. -/
theorem EthH512.ssz_decode_fixed_vec_eq :
    primitive_types.H512.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.H512.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `H520` is the default applied to its implementation. -/
theorem EthH520.ssz_append_fixed_slice_eq :
    ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `H520` is the default applied to its implementation. -/
theorem EthH520.ssz_decode_fixed_vec_eq :
    ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `U64` is the default applied to its implementation. -/
theorem EthU64.ssz_append_fixed_slice_eq :
    ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `U64` is the default applied to its implementation. -/
theorem EthU64.ssz_decode_fixed_vec_eq :
    ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `U128` is the default applied to its implementation. -/
theorem EthU128.ssz_append_fixed_slice_eq :
    primitive_types.U128.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.U128.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `U128` is the default applied to its implementation. -/
theorem EthU128.ssz_decode_fixed_vec_eq :
    primitive_types.U128.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.U128.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `U256` is the default applied to its implementation. -/
theorem EthU256.ssz_append_fixed_slice_eq :
    primitive_types.U256.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.U256.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `U256` is the default applied to its implementation. -/
theorem EthU256.ssz_decode_fixed_vec_eq :
    primitive_types.U256.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.U256.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-- The `ssz_append_fixed_slice` of `U512` is the default applied to its implementation. -/
theorem EthU512.ssz_append_fixed_slice_eq :
    primitive_types.U512.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice = encode.SszEncode.ssz_append_fixed_slice.default primitive_types.U512.Insts.LibsszEncodeSszEncode :=
  append_fixed_slice_default_congr _ _ rfl rfl

/-- The `ssz_decode_fixed_vec` of `U512` is the default applied to its implementation. -/
theorem EthU512.ssz_decode_fixed_vec_eq :
    primitive_types.U512.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default primitive_types.U512.Insts.LibsszDecodeSszDecode :=
  decode_fixed_vec_default_congr _ _ rfl rfl

/-! ## Slices of items: the default `ssz_append_fixed_slice` -/

/-- **Encode a slice of `H32`**: the 4 bytes of each item, one after the other. -/
theorem EthH32.ssz_append_fixed_slice.spec (items : Slice ethereum_types.hash.H32)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 4 * items.length ≤ Usize.max) :
    ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH32.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 4#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 4#usize a buf1 hb1

/-- **Encode a slice of `H64`**: the 8 bytes of each item, one after the other. -/
theorem EthH64.ssz_append_fixed_slice.spec (items : Slice ethereum_types.hash.H64)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 8 * items.length ≤ Usize.max) :
    ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH64.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 8#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 8#usize a buf1 hb1

/-- **Encode a slice of `H128`**: the 16 bytes of each item, one after the other. -/
theorem EthH128.ssz_append_fixed_slice.spec (items : Slice primitive_types.H128)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 16 * items.length ≤ Usize.max) :
    primitive_types.H128.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH128.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 16#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 16#usize a buf1 hb1

/-- **Encode a slice of `H160`**: the 20 bytes of each item, one after the other. -/
theorem EthH160.ssz_append_fixed_slice.spec (items : Slice primitive_types.H160)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 20 * items.length ≤ Usize.max) :
    primitive_types.H160.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH160.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 20#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 20#usize a buf1 hb1

/-- **Encode a slice of `H256`**: the 32 bytes of each item, one after the other. -/
theorem EthH256.ssz_append_fixed_slice.spec (items : Slice primitive_types.H256)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 32 * items.length ≤ Usize.max) :
    primitive_types.H256.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH256.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 32#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 32#usize a buf1 hb1

/-- **Encode a slice of `H264`**: the 33 bytes of each item, one after the other. -/
theorem EthH264.ssz_append_fixed_slice.spec (items : Slice ethereum_types.hash.H264)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 33 * items.length ≤ Usize.max) :
    ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH264.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 33#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 33#usize a buf1 hb1

/-- **Encode a slice of `H512`**: the 64 bytes of each item, one after the other. -/
theorem EthH512.ssz_append_fixed_slice.spec (items : Slice primitive_types.H512)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 64 * items.length ≤ Usize.max) :
    primitive_types.H512.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH512.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 64#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 64#usize a buf1 hb1

/-- **Encode a slice of `H520`**: the 65 bytes of each item, one after the other. -/
theorem EthH520.ssz_append_fixed_slice.spec (items : Slice ethereum_types.hash.H520)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 65 * items.length ≤ Usize.max) :
    ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun a => bytes a.val) ⦄ := by
  rw [EthH520.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 65#usize rfl _ (fun a => by simp) ?_ items buf hb
  intro a buf1 hb1
  exact hash_append_bytes.spec 65#usize a buf1 hb1

/-- **Encode a slice of `U64`**: the 8 little-endian bytes of each item, one after the
other. -/
theorem EthU64.ssz_append_fixed_slice.spec (items : Slice ethereum_types.uint.U64)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 8 * items.length ≤ Usize.max) :
    ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++
        concatParts (items.val.map fun x => uintBytes 8 (limbsValue x.val)) ⦄ := by
  rw [EthU64.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 8#usize rfl _ (fun x => uintBytes_size _ _) ?_
    items buf hb
  intro x buf1 hb1
  exact uint_append.spec 8#usize (by rfl) x buf1 hb1

/-- **Encode a slice of `U128`**: the 16 little-endian bytes of each item, one after the
other. -/
theorem EthU128.ssz_append_fixed_slice.spec (items : Slice primitive_types.U128)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 16 * items.length ≤ Usize.max) :
    primitive_types.U128.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++
        concatParts (items.val.map fun x => uintBytes 16 (limbsValue x.val)) ⦄ := by
  rw [EthU128.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 16#usize rfl _ (fun x => uintBytes_size _ _) ?_
    items buf hb
  intro x buf1 hb1
  exact uint_append.spec 16#usize (by rfl) x buf1 hb1

/-- **Encode a slice of `U256`**: the 32 little-endian bytes of each item, one after the
other. -/
theorem EthU256.ssz_append_fixed_slice.spec (items : Slice primitive_types.U256)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 32 * items.length ≤ Usize.max) :
    primitive_types.U256.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++
        concatParts (items.val.map fun x => uintBytes 32 (limbsValue x.val)) ⦄ := by
  rw [EthU256.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 32#usize rfl _ (fun x => uintBytes_size _ _) ?_
    items buf hb
  intro x buf1 hb1
  exact uint_append.spec 32#usize (by rfl) x buf1 hb1

/-- **Encode a slice of `U512`**: the 64 little-endian bytes of each item, one after the
other. -/
theorem EthU512.ssz_append_fixed_slice.spec (items : Slice primitive_types.U512)
    (buf : alloc.vec.Vec Std.U8) (hb : buf.length + 64 * items.length ≤ Usize.max) :
    primitive_types.U512.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++
        concatParts (items.val.map fun x => uintBytes 64 (limbsValue x.val)) ⦄ := by
  rw [EthU512.ssz_append_fixed_slice_eq]
  refine append_fixed_slice_default.spec _ 64#usize rfl _ (fun x => uintBytes_size _ _) ?_
    items buf hb
  intro x buf1 hb1
  exact uint_append.spec 64#usize (by rfl) x buf1 hb1

/-! ## Lists and vectors of items: the default `ssz_decode_fixed_vec` -/

/-- **Decode a list of `H32`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 4, max]`. -/
theorem EthH32.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H32 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 4) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 4) _ 4#usize rfl rfl rfl (by decide)
    EthH32.ssz_decode_fixed_vec_eq (fun s' h' => EthH32.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H32>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH32.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H32 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 4) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH32.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H32`** (`decode_vector`), for `0 < n` and `4 · n` within
`usize`. -/
theorem EthH32.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 4 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H32 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 4) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 4) _ 4#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH32.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H64`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 8, max]`. -/
theorem EthH64.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H64 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 8) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 8) _ 8#usize rfl rfl rfl (by decide)
    EthH64.ssz_decode_fixed_vec_eq (fun s' h' => EthH64.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H64>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH64.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H64 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 8) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH64.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H64`** (`decode_vector`), for `0 < n` and `8 · n` within
`usize`. -/
theorem EthH64.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 8 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H64 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 8) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 8) _ 8#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH64.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H128`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 16, max]`. -/
theorem EthH128.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.H128.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H128 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 16) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 16) _ 16#usize rfl rfl rfl (by decide)
    EthH128.ssz_decode_fixed_vec_eq (fun s' h' => EthH128.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H128>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH128.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H128 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 16) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH128.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H128`** (`decode_vector`), for `0 < n` and `16 · n` within
`usize`. -/
theorem EthH128.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 16 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.H128.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H128 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 16) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 16) _ 16#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH128.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H160`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 20, max]`. -/
theorem EthH160.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.H160.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H160 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 20) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 20) _ 20#usize rfl rfl rfl (by decide)
    EthH160.ssz_decode_fixed_vec_eq (fun s' h' => EthH160.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H160>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH160.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H160.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H160 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 20) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH160.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H160`** (`decode_vector`), for `0 < n` and `20 · n` within
`usize`. -/
theorem EthH160.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 20 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.H160.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H160 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 20) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 20) _ 20#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH160.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H256`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 32, max]`. -/
theorem EthH256.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.H256.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H256 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 32) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 32) _ 32#usize rfl rfl rfl (by decide)
    EthH256.ssz_decode_fixed_vec_eq (fun s' h' => EthH256.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H256>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH256.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H256 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 32) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH256.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H256`** (`decode_vector`), for `0 < n` and `32 · n` within
`usize`. -/
theorem EthH256.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 32 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.H256.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H256 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 32) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 32) _ 32#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH256.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H264`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 33, max]`. -/
theorem EthH264.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H264 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 33) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 33) _ 33#usize rfl rfl rfl (by decide)
    EthH264.ssz_decode_fixed_vec_eq (fun s' h' => EthH264.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H264>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH264.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H264 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 33) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH264.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H264`** (`decode_vector`), for `0 < n` and `33 · n` within
`usize`. -/
theorem EthH264.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 33 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H264 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 33) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 33) _ 33#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH264.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H512`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 64, max]`. -/
theorem EthH512.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.H512.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H512 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 64) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 64) _ 64#usize rfl rfl rfl (by decide)
    EthH512.ssz_decode_fixed_vec_eq (fun s' h' => EthH512.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H512>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH512.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.H512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H512 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 64) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH512.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H512`** (`decode_vector`), for `0 < n` and `64 · n` within
`usize`. -/
theorem EthH512.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 64 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.H512.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.H512 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 64) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 64) _ 64#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH512.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `H520`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 65, max]`. -/
theorem EthH520.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H520 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 65) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 65) _ 65#usize rfl rfl rfl (by decide)
    EthH520.ssz_decode_fixed_vec_eq (fun s' h' => EthH520.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<H520>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthH520.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H520 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.list (.byteVector 65) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthH520.decode_list.spec s _ hs

/-- **Decode a vector of `n` `H520`** (`decode_vector`), for `0 < n` and `65 · n` within
`usize`. -/
theorem EthH520.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 65 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.hash.H520 => .seq (v.val.map (fun a => .bytes (bytes a.val)))) r
        (deserialize (.vector (.byteVector 65) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 65) _ 65#usize rfl (by decide) rfl rfl
    (fun s max hs => EthH520.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `U64`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[uint64, max]`. -/
theorem EthU64.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.uint.U64 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.list Desc.uint64 max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ Desc.uint64 _ 8#usize rfl rfl rfl (by decide)
    EthU64.ssz_decode_fixed_vec_eq (fun s' _ => EthU64.from_ssz_bytes.spec s') s max hs

/-- **`Vec<U64>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthU64.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.uint.U64 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.list Desc.uint64 core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthU64.decode_list.spec s _ hs

/-- **Decode a vector of `n` `U64`** (`decode_vector`), for `0 < n` and `8 · n` within
`usize`. -/
theorem EthU64.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 8 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec ethereum_types.uint.U64 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.vector Desc.uint64 n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ Desc.uint64 _ 8#usize rfl (by decide) rfl rfl
    (fun s max hs => EthU64.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `U128`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[uint128, max]`. -/
theorem EthU128.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.U128.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U128 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.list Desc.uint128 max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ Desc.uint128 _ 16#usize rfl rfl rfl (by decide)
    EthU128.ssz_decode_fixed_vec_eq (fun s' _ => EthU128.from_ssz_bytes.spec s') s max hs

/-- **`Vec<U128>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthU128.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.U128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U128 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.list Desc.uint128 core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthU128.decode_list.spec s _ hs

/-- **Decode a vector of `n` `U128`** (`decode_vector`), for `0 < n` and `16 · n` within
`usize`. -/
theorem EthU128.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 16 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.U128.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U128 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.vector Desc.uint128 n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ Desc.uint128 _ 16#usize rfl (by decide) rfl rfl
    (fun s max hs => EthU128.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `U256`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[uint256, max]`. -/
theorem EthU256.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.U256.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U256 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.list Desc.uint256 max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ Desc.uint256 _ 32#usize rfl rfl rfl (by decide)
    EthU256.ssz_decode_fixed_vec_eq (fun s' _ => EthU256.from_ssz_bytes.spec s') s max hs

/-- **`Vec<U256>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthU256.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.U256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U256 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.list Desc.uint256 core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthU256.decode_list.spec s _ hs

/-- **Decode a vector of `n` `U256`** (`decode_vector`), for `0 < n` and `32 · n` within
`usize`. -/
theorem EthU256.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 32 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.U256.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U256 => .seq (v.val.map (fun x => .uint (limbsValue x.val)))) r
        (deserialize (.vector Desc.uint256 n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ Desc.uint256 _ 32#usize rfl (by decide) rfl rfl
    (fun s max hs => EthU256.decode_list.spec s max hs) s n hn hkn hs

/-- **Decode a list of `U512`** (`decode_list_with_max`, through the default
`ssz_decode_fixed_vec`) against `List[byteVector 64, max]`. -/
theorem EthU512.decode_list.spec (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max primitive_types.U512.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U512 => .seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) r
        (deserialize (.list (.byteVector 64) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list_default.spec _ (.byteVector 64) _ 64#usize rfl rfl rfl (by decide)
    EthU512.ssz_decode_fixed_vec_eq (fun s' h' => EthU512.from_ssz_bytes.spec s' (by rw [h']; decide)) s max hs

/-- **`Vec<U512>::from_ssz_bytes`**: `decode_list_with_max` without a limit (`usize::MAX`). -/
theorem EthU512.vec_from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes primitive_types.U512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U512 => .seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) r
        (deserialize (.list (.byteVector 64) core.num.Usize.MAX.val) (bytes s.val)) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  exact EthU512.decode_list.spec s _ hs

/-- **Decode a vector of `n` `U512`** (`decode_vector`), for `0 < n` and `64 · n` within
`usize`. -/
theorem EthU512.decode_vector.spec (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hkn : 64 * n.val ≤ Usize.max) (hs : s.length < 2 ^ 32) :
    decode.decode_vector primitive_types.U512.Insts.LibsszDecodeSszDecode s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec primitive_types.U512 => .seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) r
        (deserialize (.vector (.byteVector 64) n.val) (bytes s.val)) ⦄ :=
  decode_fixed_vector.spec _ (.byteVector 64) _ 64#usize rfl (by decide) rfl rfl
    (fun s max hs => EthU512.decode_list.spec s max hs) s n hn hkn hs


/-! ## `to_ssz`: the defaults -/

/-- The default `to_ssz`: `ssz_append` on a new, empty `Vec`, so the encoding alone, for any
implementation whose `ssz_append` appends EthLib's encoding of `v` as a `d` to any buffer with
room for `w` more bytes. -/
theorem to_ssz_default.spec {T : Type} (inst : encode.SszEncode T) (x : T) (n : Std.Usize)
    (hlen : inst.encoded_len x = ok n) (d : Desc) (v : Value) (w : Nat) (hw : w ≤ Usize.max)
    (happ : ∀ buf : alloc.vec.Vec Std.U8, buf.length + w ≤ Usize.max →
      inst.ssz_append x buf ⦃ buf' =>
        ∃ enc, serialize d v = .ok enc ∧ bytes buf'.val = bytes buf.val ++ enc ⦄) :
    encode.SszEncode.to_ssz.default inst x ⦃ out =>
      ∃ enc, serialize d v = .ok enc ∧ bytes out.val = enc ⦄ := by
  unfold encode.SszEncode.to_ssz.default
  rw [hlen, bind_ok]
  apply WP.spec_mono (happ _ (by simpa [alloc.vec.Vec.with_capacity] using hw))
  rintro out ⟨enc, he, hb⟩
  exact ⟨enc, he, by simpa [alloc.vec.Vec.with_capacity, bytes] using hb⟩

/-- `Vec<T>::to_ssz` for a fixed-size `T` of `w` bytes that keeps the default
`ssz_fixed_slice_to_vec`: the encodings of the items, one after the other. -/
theorem vec_to_ssz_fixed_slice.spec {T : Type} (inst : encode.SszEncode T) (w : Std.Usize)
    (encOf : T → Bytes) (hfix : inst.is_fixed_size = ok true) (hw : inst.fixed_size = ok w)
    (hdef : inst.ssz_fixed_slice_to_vec = encode.SszEncode.ssz_fixed_slice_to_vec.default inst)
    -- the slice encode of `T` appends the encodings of the items
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + w.val * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map encOf) ⦄)
    (v : alloc.vec.Vec T) (hsz : w.val * v.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz inst v ⦃ out =>
      bytes out.val = concatParts (v.val.map encOf) ⦄ := by
  unfold alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz
  simp only [hfix, bind_ok, ↓reduceIte, hdef]
  have h := ssz_fixed_slice_to_vec.default.spec inst encOf w hw hslice (alloc.vec.Vec.deref v)
    (by simpa [alloc.vec.Vec.deref] using hsz)
  simpa [alloc.vec.Vec.deref] using h

/-- `Vec<T>::to_ssz` for items that encode as a `byteVector N` of their bytes `bytesOf`:
EthLib's encoding of a list of `byteVector N` within its limit. -/
theorem bytes_vec_to_ssz.spec {T : Type} (inst : encode.SszEncode T) (N : Std.Usize)
    (bytesOf : T → Bytes) (hsize : ∀ x, (bytesOf x).size = N.val)
    (hfix : inst.is_fixed_size = ok true) (hw : inst.fixed_size = ok N)
    (hdef : inst.ssz_fixed_slice_to_vec = encode.SszEncode.ssz_fixed_slice_to_vec.default inst)
    (hN : N.val < 2 ^ 32)
    -- the slice encode of `T` appends the bytes of the items
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + N.val * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map bytesOf) ⦄)
    (v : alloc.vec.Vec T) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : N.val * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz inst v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector N.val) limit)
        (.seq (v.val.map fun x => .bytes (bytesOf x))) = .ok enc ∧ bytes out.val = enc ⦄ := by
  apply WP.spec_mono (vec_to_ssz_fixed_slice.spec inst N bytesOf hfix hw hdef hslice v
    (by scalar_tac))
  intro out h
  refine ⟨_, ?_, h⟩
  have hs := serialize_list_byteVector N.val limit (v.val.map bytesOf)
    (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact hsize x) hN
    (by simpa using hl) (by simpa using hsz)
  rw [List.map_map] at hs
  exact hs

/-- `Vec<T>::to_ssz` for a hash type, the `N` bytes `a.val`: EthLib's encoding of a list of
`byteVector N` within its limit. -/
theorem hash_vec_to_ssz.spec {N : Std.Usize} (inst : encode.SszEncode (Array Std.U8 N))
    (hfix : inst.is_fixed_size = ok true) (hw : inst.fixed_size = ok N)
    (hdef : inst.ssz_fixed_slice_to_vec = encode.SszEncode.ssz_fixed_slice_to_vec.default inst)
    (hN : N.val < 2 ^ 32)
    -- the slice encode appends the bytes of the items
    (hslice : ∀ (s : Slice (Array Std.U8 N)) (b : alloc.vec.Vec Std.U8),
      b.length + N.val * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map fun a => bytes a.val) ⦄)
    (v : alloc.vec.Vec (Array Std.U8 N)) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : N.val * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz inst v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector N.val) limit)
        (.seq (v.val.map fun a => .bytes (bytes a.val))) = .ok enc ∧ bytes out.val = enc ⦄ :=
  bytes_vec_to_ssz.spec inst N (fun a => bytes a.val) (fun a => by simp) hfix hw hdef hN hslice
    v limit hl hsz

/-- `Vec<T>::to_ssz` for an integer type of `K` limbs and `M = 8 · K` bytes: EthLib's encoding
of a list of `uint M` within its limit. -/
theorem uint_vec_to_ssz.spec {K : Std.Usize} (inst : encode.SszEncode (Array Std.U64 K))
    (M : Std.Usize) (hM : M.val = 8 * K.val)
    (hfix : inst.is_fixed_size = ok true) (hw : inst.fixed_size = ok M)
    (hdef : inst.ssz_fixed_slice_to_vec = encode.SszEncode.ssz_fixed_slice_to_vec.default inst)
    -- the slice encode appends the little-endian bytes of the items
    (hslice : ∀ (s : Slice (Array Std.U64 K)) (b : alloc.vec.Vec Std.U8),
      b.length + M.val * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++
          concatParts (s.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄)
    (v : alloc.vec.Vec (Array Std.U64 K)) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : M.val * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz inst v ⦃ out =>
      ∃ enc, serialize (.list (.uint M.val) limit)
        (.seq (v.val.map fun x => .uint (limbsValue x.val))) = .ok enc ∧
        bytes out.val = enc ⦄ := by
  apply WP.spec_mono (vec_to_ssz_fixed_slice.spec inst M _ hfix hw hdef hslice v (by scalar_tac))
  intro out h
  refine ⟨_, ?_, h⟩
  have hfit : ∀ n ∈ v.val.map (fun x => limbsValue x.val), n < 2 ^ (8 * M.val) := by
    simp only [List.mem_map]
    rintro _ ⟨x, _, rfl⟩
    have := limbsValue_lt x.val
    rw [Array.length_eq] at this
    rw [hM, ← Nat.mul_assoc]; exact this
  have hs := serialize_list_uint M.val limit _ hfit (by simpa using hl) (by simpa using hsz)
  simp only [List.map_map] at hs
  exact hs

/-! ## `to_ssz` of the items and of `Vec`s of them -/

/-- **`H32::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 4`. -/
theorem EthH32.to_ssz.spec (a : ethereum_types.hash.H32) :
    ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 4) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode a _ rfl _ _ 4 (by scalar_tac) (EthH32.ssz_append.spec a)

/-- **`Vec<H32>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH32.vec_to_ssz.spec (v : alloc.vec.Vec ethereum_types.hash.H32) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 4 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 4) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH32.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H64::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 8`. -/
theorem EthH64.to_ssz.spec (a : ethereum_types.hash.H64) :
    ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 8) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode a _ rfl _ _ 8 (by scalar_tac) (EthH64.ssz_append.spec a)

/-- **`Vec<H64>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH64.vec_to_ssz.spec (v : alloc.vec.Vec ethereum_types.hash.H64) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 8 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 8) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH64.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H128::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 16`. -/
theorem EthH128.to_ssz.spec (a : primitive_types.H128) :
    primitive_types.H128.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 16) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.H128.Insts.LibsszEncodeSszEncode a _ rfl _ _ 16 (by scalar_tac) (EthH128.ssz_append.spec a)

/-- **`Vec<H128>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH128.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.H128) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 16 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.H128.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 16) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec primitive_types.H128.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH128.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H160::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 20`. -/
theorem EthH160.to_ssz.spec (a : primitive_types.H160) :
    primitive_types.H160.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 20) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.H160.Insts.LibsszEncodeSszEncode a _ rfl _ _ 20 (by scalar_tac) (EthH160.ssz_append.spec a)

/-- **`Vec<H160>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH160.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.H160) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 20 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.H160.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 20) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec primitive_types.H160.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH160.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H256::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 32`. -/
theorem EthH256.to_ssz.spec (a : primitive_types.H256) :
    primitive_types.H256.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 32) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.H256.Insts.LibsszEncodeSszEncode a _ rfl _ _ 32 (by scalar_tac) (EthH256.ssz_append.spec a)

/-- **`Vec<H256>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH256.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.H256) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 32 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.H256.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 32) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec primitive_types.H256.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH256.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H264::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 33`. -/
theorem EthH264.to_ssz.spec (a : ethereum_types.hash.H264) :
    ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 33) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode a _ rfl _ _ 33 (by scalar_tac) (EthH264.ssz_append.spec a)

/-- **`Vec<H264>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH264.vec_to_ssz.spec (v : alloc.vec.Vec ethereum_types.hash.H264) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 33 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 33) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH264.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H512::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 64`. -/
theorem EthH512.to_ssz.spec (a : primitive_types.H512) :
    primitive_types.H512.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 64) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.H512.Insts.LibsszEncodeSszEncode a _ rfl _ _ 64 (by scalar_tac) (EthH512.ssz_append.spec a)

/-- **`Vec<H512>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH512.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.H512) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 64 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.H512.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 64) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec primitive_types.H512.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH512.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`H520::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 65`. -/
theorem EthH520.to_ssz.spec (a : ethereum_types.hash.H520) :
    ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode.to_ssz a ⦃ out =>
      ∃ enc, serialize (.byteVector 65) (.bytes (bytes a.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode a _ rfl _ _ 65 (by scalar_tac) (EthH520.ssz_append.spec a)

/-- **`Vec<H520>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthH520.vec_to_ssz.spec (v : alloc.vec.Vec ethereum_types.hash.H520) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 65 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 65) limit) (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  hash_vec_to_ssz.spec ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode rfl rfl rfl (by decide)
    (fun s b hb => EthH520.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`U64::to_ssz`** (the default): a new `Vec` that holds the encoding as a `uint64`. -/
theorem EthU64.to_ssz.spec (x : ethereum_types.uint.U64) :
    ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode.to_ssz x ⦃ out =>
      ∃ enc, serialize Desc.uint64 (.uint (limbsValue x.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode x _ rfl _ _ 8 (by scalar_tac) (EthU64.ssz_append.spec x)

/-- **`Vec<U64>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthU64.vec_to_ssz.spec (v : alloc.vec.Vec ethereum_types.uint.U64) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 8 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list Desc.uint64 limit) (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  uint_vec_to_ssz.spec ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode 8#usize (by rfl) rfl rfl rfl
    (fun s b hb => EthU64.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`U128::to_ssz`** (the default): a new `Vec` that holds the encoding as a `uint128`. -/
theorem EthU128.to_ssz.spec (x : primitive_types.U128) :
    primitive_types.U128.Insts.LibsszEncodeSszEncode.to_ssz x ⦃ out =>
      ∃ enc, serialize Desc.uint128 (.uint (limbsValue x.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.U128.Insts.LibsszEncodeSszEncode x _ rfl _ _ 16 (by scalar_tac) (EthU128.ssz_append.spec x)

/-- **`Vec<U128>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthU128.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.U128) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 16 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.U128.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list Desc.uint128 limit) (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  uint_vec_to_ssz.spec primitive_types.U128.Insts.LibsszEncodeSszEncode 16#usize (by rfl) rfl rfl rfl
    (fun s b hb => EthU128.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`U256::to_ssz`** (the default): a new `Vec` that holds the encoding as a `uint256`. -/
theorem EthU256.to_ssz.spec (x : primitive_types.U256) :
    primitive_types.U256.Insts.LibsszEncodeSszEncode.to_ssz x ⦃ out =>
      ∃ enc, serialize Desc.uint256 (.uint (limbsValue x.val)) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.U256.Insts.LibsszEncodeSszEncode x _ rfl _ _ 32 (by scalar_tac) (EthU256.ssz_append.spec x)

/-- **`Vec<U256>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthU256.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.U256) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 32 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.U256.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list Desc.uint256 limit) (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  uint_vec_to_ssz.spec primitive_types.U256.Insts.LibsszEncodeSszEncode 32#usize (by rfl) rfl rfl rfl
    (fun s b hb => EthU256.ssz_append_fixed_slice.spec s b hb) v limit hl hsz

/-- **`U512::to_ssz`** (the default): a new `Vec` that holds the encoding as a `byteVector 64`. -/
theorem EthU512.to_ssz.spec (x : primitive_types.U512) :
    primitive_types.U512.Insts.LibsszEncodeSszEncode.to_ssz x ⦃ out =>
      ∃ enc, serialize (.byteVector 64) (.bytes (uintBytes 64 (limbsValue x.val))) = .ok enc ∧ bytes out.val = enc ⦄ :=
  to_ssz_default.spec primitive_types.U512.Insts.LibsszEncodeSszEncode x _ rfl _ _ 64 (by scalar_tac) (EthU512.ssz_append.spec x)

/-- **`Vec<U512>::to_ssz`** (the default `ssz_fixed_slice_to_vec`): EthLib's encoding of a list
within its limit. -/
theorem EthU512.vec_to_ssz.spec (v : alloc.vec.Vec primitive_types.U512) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : 64 * v.length < 2 ^ 32) :
    alloc.vec.Vec.Insts.LibsszEncodeSszEncode.to_ssz primitive_types.U512.Insts.LibsszEncodeSszEncode v ⦃ out =>
      ∃ enc, serialize (.list (.byteVector 64) limit) (.seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) = .ok enc ∧
        bytes out.val = enc ⦄ :=
  bytes_vec_to_ssz.spec primitive_types.U512.Insts.LibsszEncodeSszEncode 64#usize _ (fun x => uintBytes_size 64 _) rfl rfl rfl
    (by decide) (fun s b hb => EthU512.ssz_append_fixed_slice.spec s b hb) v limit hl hsz


end Libssz.Proofs
