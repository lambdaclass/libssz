module
public import Libssz.Proofs.VarLists
@[expose] public section

/-!
# Vectors, libssz ≡ EthLib

`decode_vector` reads a vector of exactly `n` items, and checks the count before it decodes any
item.

* Fixed-size items of `w` bytes: the input must have exactly `n · w` bytes. It is then read as a
  list of the same items, so `decode_fixed_vector.spec` takes the list theorem of the item type
  as its hypothesis.
* Variable-size items: the table of `n` offsets must fit in the input, and the first offset must
  be `4n`. `decode_var_vector.spec` holds for any item type whose decode matches EthLib.

A vector encodes as a list of the same items: `serialize_vector_eq_list`.

When `n · w`, or the `4n` bytes of the offset table, does not fit in a `usize`, `decode_vector`
refuses every input, of any length, with `usize::MAX` as the expected size:
`decode_fixed_vector.overflow_spec` and `decode_var_vector.overflow_spec`.

These theorems take `0 < n`: SSZ has no vector of length 0. There the two sides differ, and
libssz decides: it accepts only the empty input, while EthLib's `vectorSlices` accepts any input
for variable-size items.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open libssz_codec
open Libssz.Proofs

namespace Libssz.Proofs

/-- A sequence of `n` values encodes the same as a vector of `n` and as a list with limit `n`. -/
theorem serialize_vector_eq_list (d : Desc) (n : Nat) (vs : List Value) (h : vs.length = n) :
    serialize (.vector d n) (.seq vs) = serialize (.list d n) (.seq vs) := by
  simp only [serialize, h, beq_self_eq_true, le_refl, ↓reduceIte]

/-- **Decode of a vector of fixed-size items**, from the list theorem of the item type, for
`0 < n` and `n · w` within `usize`. -/
theorem decode_fixed_vector.spec {T : Type} (inst : decode.SszDecode T) (d : Desc)
    (toV : T → Value) (w : Std.Usize) (hd : d.fixedSize = some w.val) (hw : 0 < w.val)
    (hfix : inst.is_fixed_size = ok true) (hsize : inst.fixed_size = ok w)
    (hlist : ∀ (s : Slice Std.U8) (max : Std.Usize), s.length < 2 ^ 32 →
      decode.decode_list_with_max inst s max ⦃ r =>
        Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
          (deserialize (.list d max.val) (bytes s.val)) ⦄)
    (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val) (hwn : w.val * n.val ≤ Usize.max)
    (hs : s.length < 2 ^ 32) :
    decode.decode_vector inst s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
        (deserialize (.vector d n.val) (bytes s.val)) ⦄ := by
  have hlen := Slice.len_val s
  have hcm := Usize.checked_mul_bv_spec w n
  cases hc : Usize.checked_mul w n with
  | none =>
    rw [hc] at hcm
    exfalso
    have : Usize.max = Usize.max := rfl
    scalar_tac
  | some z =>
  rw [hc] at hcm
  obtain ⟨_, hz, _⟩ := hcm
  have hw0 : w ≠ 0#usize := by intro h; rw [h] at hw; simp at hw
  have h32 : ¬ ((↑s : List Std.U8).length ≥ 2 ^ (8 * bytesPerOffset)) := by
    norm_num [bytesPerOffset]; exact hs
  have hvec : decode.decode_vector inst s n =
      if (s.len != z) = true then
        ok (core.result.Result.Err (error.DecodeError.InvalidFixedLength z s.len))
      else inst.ssz_decode_fixed_vec s := by
    have hn0 : n ≠ 0#usize := by intro h; rw [h] at hn; simp at hn
    unfold decode.decode_vector
    simp only [hn0, hfix, hsize, bind_ok, ↓reduceIte, lift, hc, hw0]
  rw [hvec]
  by_cases hsz : s.length = w.val * n.val
  · have hsz' : (↑s : List Std.U8).length = w.val * n.val := hsz
    have hpos : 0 < w.val * n.val := Nat.mul_pos hw hn
    have hdes : deserialize (.vector d n.val) (bytes s.val) =
        deserialize (.list d n.val) (bytes s.val) := by
      rw [deserialize, deserialize]
      have h32' : ¬ (w.val * n.val ≥ 2 ^ (8 * bytesPerOffset)) := by rw [← hsz']; exact h32
      have hne0 : (w.val * n.val == 0) = false := by simp; omega
      have hw0' : (w.val == 0) = false := by simp; omega
      simp only [vectorSlices, listSlices, hd, bytes_size, hsz', h32', bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hne0, hw0', Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ hw, lt_irrefl]
    have hlist' : decode.decode_list_with_max inst s n = inst.ssz_decode_fixed_vec s := by
      unfold decode.decode_list_with_max
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec s.len (y := w) (by omega)
      have hqn : ¬ (q > n) := by
        have : q.val = n.val := by rw [hqv, hlen, hsz, Nat.mul_div_cancel_left _ hw]
        scalar_tac
      have hwn0 : ¬ (w.val * n.val = 0) := by omega
      simp only [core.slice.Slice.is_empty, bind_ok, Bool.false_eq_true,
        ↓reduceIte, hfix, hsize, hw0, core.num.Usize.is_multiple_of, UScalar.is_multiple_of, hlen,
        hsz, Nat.mul_mod_right, beq_self_eq_true, hq, hqn, hwn0, decide_false]
    have hlen_z : (s.len != z) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      rw [hlen, hz, hsz]
    simp only [hdes, hlen_z, Bool.false_eq_true, ↓reduceIte]
    rw [← hlist']
    exact hlist s n hs
  · have hsz' : ¬ ((↑s : List Std.U8).length = w.val * n.val) := hsz
    have hlen_z : (s.len != z) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hsz
      rw [← hlen, h, hz]
    rw [deserialize]
    simp only [hlen_z, ↓reduceIte, WP.spec_ok, vectorSlices, hd, bytes_size, h32, hsz',
      bne_iff_ne, ne_eq, not_false_eq_true]
    have := ErrMatch.fixedLength z s.len
    rw [hz, hlen] at this
    show Agrees _ _ (Except.error (Err.scope (w.val * n.val) (↑s : List Std.U8).length))
    exact this

/-- **Decode of a vector of variable-size items, for any item type.** If the decode of each
item matches `deserialize d` (`helem`), the decode of the vector matches
`deserialize (.vector d n)`, for `0 < n` and `4n` within `usize`. -/
theorem decode_var_vector.spec {T : Type} (inst : decode.SszDecode T) (d : Desc)
    (toV : T → Value) (hd : d.fixedSize = none) (hvar : inst.is_fixed_size = ok false)
    (helem : ∀ s : Slice Std.U8, s.length < 2 ^ 32 →
      inst.from_ssz_bytes s ⦃ r => Agrees toV r (deserialize d (bytes s.val)) ⦄)
    (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val) (hn4 : 4 * n.val ≤ Usize.max)
    (hs : s.length < 2 ^ 32) :
    decode.decode_vector inst s n ⦃ r =>
      Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
        (deserialize (.vector d n.val) (bytes s.val)) ⦄ := by
  unfold decode.decode_vector
  have hlen := Slice.len_val s
  simp only [hvar, bind_ok, Bool.false_eq_true, ↓reduceIte, BYTES_PER_LENGTH_OFFSET]
  have hcm := Usize.checked_mul_bv_spec 4#usize n
  cases hc : Usize.checked_mul 4#usize n with
  | none =>
    rw [hc] at hcm
    exfalso
    scalar_tac
  | some tb =>
  rw [hc] at hcm
  obtain ⟨_, htb, _⟩ := hcm
  have htb' : tb.val = 4 * n.val := by rw [htb]; rfl
  have hn0 : n ≠ 0#usize := by intro h; rw [h] at hn; simp at hn
  simp only [lift, bind_ok, hn0, ↓reduceIte]
  have h32 : ¬ ((↑s : List Std.U8).length ≥ 2 ^ (8 * bytesPerOffset)) := by
    norm_num [bytesPerOffset]; exact hs
  rw [deserialize]
  simp only [vectorSlices, hd, bytes_size, h32, ↓reduceIte, bytesPerOffset]
  have hn0' : (n.val == 0) = false := by simp; omega
  simp only [hn0', Bool.false_eq_true, ↓reduceIte]
  by_cases htab : s.length < n.val * 4
  · -- the table of `n` offsets does not fit
    have htabr : s.len < tb := by scalar_tac
    have htab' : (↑s : List Std.U8).length < n.val * 4 := htab
    simp only [htabr, ↓reduceIte, WP.spec_ok, htab']
    have := ErrMatch.fixedPart tb s.len
    rw [htb', hlen, Nat.mul_comm] at this
    exact this
  have htabr : ¬ (s.len < tb) := by scalar_tac
  have htab' : ¬ ((↑s : List Std.U8).length < n.val * 4) := htab
  simp only [htabr, ↓reduceIte, htab']
  step with read_offset.spec s 0#usize (by simp; omega) as ⟨ r, hr ⟩
  cases r with
  | Err e => exact hr.elim
  | Ok first =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hF : first.val = readUint (bytes s.val) 0 4 := hr
  have hoffs : readOffsets (bytes s.val) n.val = (List.range n.val).map (offAt s) := rfl
  have hhead : ((List.range n.val).map (offAt s)).headD 0 = readUint (bytes s.val) 0 4 := by
    obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
    rw [hm, List.range_succ_eq_map]
    rfl
  rw [hoffs, hhead]
  by_cases hfo : readUint (bytes s.val) 0 4 = n.val * 4
  swap
  · -- the first offset is not the width of the table
    have hfor : (first != tb) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hfo
      rw [← hF, h, htb', Nat.mul_comm]
    have hfo' : (readUint (bytes s.val) 0 4 != n.val * 4) = true := by simpa using hfo
    simp only [hfor, ↓reduceIte, WP.spec_ok, hfo']
    have := ErrMatch.firstOffsetAt tb first
    rw [htb', hF, Nat.mul_comm] at this
    exact this
  have hfor : (first != tb) = false := by
    simp only [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    rw [hF, hfo, htb', Nat.mul_comm]
  have hfo' : (readUint (bytes s.val) 0 4 != n.val * 4) = false := by simpa using hfo
  simp only [hfor, Bool.false_eq_true, ↓reduceIte, hfo']
  exact decode_table_items.spec inst d toV helem s n hs (by omega) hn

/-- **Decode of a vector of fixed-size items whose size does not fit in a `usize`.** `n` items
of `w` bytes take more than `usize::MAX` bytes, so `decode_vector` refuses every input, of any
length up to and including `usize::MAX`, with `usize::MAX` as the expected size. -/
theorem decode_fixed_vector.overflow_spec {T : Type} (inst : decode.SszDecode T) (w : Std.Usize)
    (hfix : inst.is_fixed_size = ok true) (hsize : inst.fixed_size = ok w)
    (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val) (hw : 0 < w.val)
    (hwn : Usize.max < w.val * n.val) :
    decode.decode_vector inst s n =
      ok (core.result.Result.Err
        (error.DecodeError.InvalidFixedLength core.num.Usize.MAX s.len)) := by
  have hc : Usize.checked_mul w n = none := by
    have hcm := Usize.checked_mul_bv_spec w n
    cases hc : Usize.checked_mul w n with
    | none => rfl
    | some z =>
      rw [hc] at hcm
      obtain ⟨hle, _, _⟩ := hcm
      exact absurd hle (Nat.not_le.mpr hwn)
  have hn0 : n ≠ 0#usize := by intro h; rw [h] at hn; simp at hn
  have hw0 : w ≠ 0#usize := by intro h; rw [h] at hw; simp at hw
  unfold decode.decode_vector
  simp only [hn0, hfix, hsize, bind_ok, ↓reduceIte, lift, hc, hw0]

/-- **Decode of a vector of variable-size items whose offset table does not fit in a `usize`.**
The `4n` bytes of the table of `n` offsets are more than `usize::MAX`, so `decode_vector` refuses
every input, of any length up to and including `usize::MAX`, with `usize::MAX` as the expected
size. -/
theorem decode_var_vector.overflow_spec {T : Type} (inst : decode.SszDecode T)
    (hvar : inst.is_fixed_size = ok false) (s : Slice Std.U8) (n : Std.Usize) (hn : 0 < n.val)
    (hn4 : Usize.max < 4 * n.val) :
    decode.decode_vector inst s n =
      ok (core.result.Result.Err
        (error.DecodeError.InvalidByteLength core.num.Usize.MAX s.len)) := by
  have hc : Usize.checked_mul 4#usize n = none := by
    have hcm := Usize.checked_mul_bv_spec 4#usize n
    cases hc : Usize.checked_mul 4#usize n with
    | none => rfl
    | some z =>
      rw [hc] at hcm
      obtain ⟨hle, _, _⟩ := hcm
      have hle' : 4 * n.val ≤ Usize.max := hle
      omega
  have hn0 : n ≠ 0#usize := by intro h; rw [h] at hn; simp at hn
  unfold decode.decode_vector
  simp only [hn0, hvar, bind_ok, Bool.false_eq_true, ↓reduceIte, lift, BYTES_PER_LENGTH_OFFSET,
    hc]

end Libssz.Proofs
