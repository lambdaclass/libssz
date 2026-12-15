module
public import Libssz.Merkle.Proofs.Tree40
public import EthLib.Serialization.Proofs.Ssz.Codec.Binding40
@[expose] public section

/-!
# 40-byte SSZ Packing, `active_fields`, Basic Types, and List Roots

Proves that `pack_padded32_40`, `pack_packed40`, `pack_40`, `active_fields_word_40` /
`mix_in_active_fields_40`, basic `HashTreeRoot40` implementations, and the EIP-8141 list root
helpers refine `EthLib.Serialization.Ssz`'s `Scheme40` specification.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Merkle

/-! ## `pack_padded32_40`, `pack_packed40`, `pack_40` -/

private theorem pack_packed40_inner.spec (values : Slice Std.U8) (start take : Std.Usize)
    (node : Node40) (j : Std.Usize)
    (htake : take.val ≤ 40) (hbound : start.val + take.val ≤ values.length)
    (hj : j.val ≤ take.val)
    (hpre : ∀ m < j.val, node.val[m]? = values.val[start.val + m]?)
    (hpost : ∀ m, j.val ≤ m → m < 40 → node.val[m]? = some 0#u8) :
    merkle40.pack_packed40_loop0_loop0 values start take node j ⦃ r =>
      (∀ m < take.val, r.val[m]? = values.val[start.val + m]?) ∧
      (∀ m, take.val ≤ m → m < 40 → r.val[m]? = some 0#u8) ⦄ := by
  unfold merkle40.pack_packed40_loop0_loop0
  spec_split
  · rename_i hlt
    step as ⟨ i, hi ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ node1, hnode1 ⟩
    step as ⟨ j1, hj1 ⟩
    apply pack_packed40_inner.spec values start take node1 j1 htake hbound (by scalar_tac)
    · intro m hm
      rw [hnode1, Array.set_val_eq]
      by_cases hmj : m = j.val
      · subst hmj
        rw [List.getElem?_set_self (by scalar_tac), hb,
          List.getElem?_eq_getElem (by scalar_tac)]
        congr 1; simp [hi]
      · rw [List.getElem?_set_ne (Ne.symm hmj)]
        exact hpre m (by omega)
    · intro m hm1 hm2
      rw [hnode1, Array.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hpost m (by omega) hm2
  · simp only [WP.spec_ok]
    have hjeq : j.val = take.val := by scalar_tac
    rw [hjeq] at hpre hpost
    exact ⟨ hpre, hpost ⟩
termination_by take.val - j.val
decreasing_by scalar_decr_tac

private theorem pack_padded32_inner.spec (values : Slice Std.U8) (start take : Std.Usize)
    (node : Node40) (j : Std.Usize)
    (htake : take.val ≤ 32) (hbound : start.val + take.val ≤ values.length)
    (hj : j.val ≤ take.val)
    (hpre : ∀ m < j.val, node.val[m]? = values.val[start.val + m]?)
    (hpost : ∀ m, j.val ≤ m → m < 40 → node.val[m]? = some 0#u8) :
    merkle40.pack_padded32_40_loop0_loop0 values start take node j ⦃ r =>
      (∀ m < take.val, r.val[m]? = values.val[start.val + m]?) ∧
      (∀ m, take.val ≤ m → m < 40 → r.val[m]? = some 0#u8) ⦄ := by
  unfold merkle40.pack_padded32_40_loop0_loop0
  spec_split
  · rename_i hlt
    step as ⟨ i, hi ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ node1, hnode1 ⟩
    step as ⟨ j1, hj1 ⟩
    apply pack_padded32_inner.spec values start take node1 j1 htake hbound (by scalar_tac)
    · intro m hm
      rw [hnode1, Array.set_val_eq]
      by_cases hmj : m = j.val
      · subst hmj
        rw [List.getElem?_set_self (by scalar_tac), hb,
          List.getElem?_eq_getElem (by scalar_tac)]
        congr 1; simp [hi]
      · rw [List.getElem?_set_ne (Ne.symm hmj)]
        exact hpre m (by omega)
    · intro m hm1 hm2
      rw [hnode1, Array.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hpost m (by omega) hm2
  · simp only [WP.spec_ok]
    have hjeq : j.val = take.val := by scalar_tac
    rw [hjeq] at hpre hpost
    exact ⟨ hpre, hpost ⟩
termination_by take.val - j.val
decreasing_by scalar_decr_tac

private theorem repeat40_getElem?_pack (j : Nat) (hj : j < 40) :
    (Array.repeat 40#usize 0#u8).val[j]? = some 0#u8 := by
  rw [Array.repeat_val, List.getElem?_replicate]
  simpa using hj

private theorem bytes_getElem_eq (l : List Std.U8) (m : Nat) (h : m < (bytes l).size) :
    (bytes l)[m] = byte (l[m]'(by simpa [Libssz.Proofs.bytes_size] using h)) := by
  simp [bytes]

private theorem bytes_getElem?_eq (l : List Std.U8) (m : Nat) :
    (bytes l)[m]? = (l[m]?).map byte := by
  by_cases h : m < l.length
  · rw [Array.getElem?_eq_getElem (by simp [Libssz.Proofs.bytes_size, h]),
      List.getElem?_eq_getElem h, Option.map_some, bytes_getElem_eq]
  · rw [Array.getElem?_eq_none (by simp [Libssz.Proofs.bytes_size]; omega),
      List.getElem?_eq_none (by omega), Option.map_none]

private theorem packBytes_chunk_eq_ofFn (data : Bytes) (k : Nat) :
    let start := k * 32
    let piece := data.extract start (start + 32)
    piece ++ _root_.Array.replicate (32 - piece.size) 0 =
      _root_.Array.ofFn (n := 32) fun off => data[start + off.val]?.getD 0 := by
  intro start piece
  have hpsz : piece.size = min (data.size - start) 32 := by
    simp [piece, Array.size_extract]; omega
  apply _root_.Array.ext
  · simp [hpsz]
  · intro m hm1 hm2
    have hm32 : m < 32 := by simpa using hm2
    simp only [Array.getElem_ofFn, Array.getElem_append]
    by_cases hlt : m < piece.size
    · simp only [hlt, ↓reduceDIte, piece, Array.getElem_extract]
      have hdm : start + m < data.size := by omega
      rw [Array.getElem?_eq_getElem hdm, Option.getD_some]
    · simp only [hlt, ↓reduceDIte, Array.getElem_replicate]
      have hge : data.size ≤ start + m := by omega
      rw [Array.getElem?_eq_none hge, Option.getD_none]

private theorem node_bytes_eq_chunk40 (values : Slice Std.U8) (k : Nat)
    (node : Node40)
    (hpre : ∀ m < min (values.length - k * 40) 40, node.val[m]? = values.val[k * 40 + m]?)
    (hpost : ∀ m, min (values.length - k * 40) 40 ≤ m → m < 40 → node.val[m]? = some 0#u8) :
    bytes node.val = _root_.Array.ofFn (n := 40) fun off =>
      (bytes values.val)[k * 40 + off.val]?.getD 0 := by
  have hnlen : node.val.length = 40 := node.property
  apply _root_.Array.ext
  · simp [Libssz.Proofs.bytes_size, hnlen]
  · intro m h1 h2
    have hm40 : m < 40 := by simpa [Libssz.Proofs.bytes_size, hnlen] using h1
    rw [bytes_getElem_eq, Array.getElem_ofFn, bytes_getElem?_eq]
    have hnb : some (node.val[m]'(by omega)) = node.val[m]? :=
      (List.getElem?_eq_getElem (by omega)).symm
    by_cases hlt : k * 40 + m < values.length
    · have hm_lt : m < min (values.length - k * 40) 40 := by omega
      have hp := hpre m hm_lt
      rw [← hnb] at hp
      rw [← hp, Option.map_some, Option.getD_some]
    · have hm_ge : min (values.length - k * 40) 40 ≤ m := by omega
      have hp := hpost m hm_ge hm40
      rw [← hnb, Option.some.injEq] at hp
      rw [hp, List.getElem?_eq_none (by simp [Slice.length] at hlt; omega),
        Option.map_none, Option.getD_none]
      rfl

private theorem node_bytes_eq_chunk32_lift (values : Slice Std.U8) (k : Nat)
    (node : Node40)
    (hpre : ∀ m < min (values.length - k * 32) 32, node.val[m]? = values.val[k * 32 + m]?)
    (hpost : ∀ m, min (values.length - k * 32) 32 ≤ m → m < 40 → node.val[m]? = some 0#u8) :
    bytes node.val = lift40 (_root_.Array.ofFn (n := 32) fun off =>
      (bytes values.val)[k * 32 + off.val]?.getD 0) := by
  have hnlen : node.val.length = 40 := node.property
  apply _root_.Array.ext
  · simp [Libssz.Proofs.bytes_size, hnlen, lift40]
  · intro m h1 h2
    have hm40 : m < 40 := by simpa [Libssz.Proofs.bytes_size, hnlen] using h1
    rw [bytes_getElem_eq]
    have hnb : some (node.val[m]'(by omega)) = node.val[m]? :=
      (List.getElem?_eq_getElem (by omega)).symm
    simp only [lift40, Array.getElem_append, Array.size_ofFn]
    by_cases hm32 : m < 32
    · simp only [hm32, ↓reduceDIte, Array.getElem_ofFn, bytes_getElem?_eq]
      by_cases hlt : k * 32 + m < values.length
      · have hm_lt : m < min (values.length - k * 32) 32 := by omega
        have hp := hpre m hm_lt
        rw [← hnb] at hp
        rw [← hp, Option.map_some, Option.getD_some]
      · have hm_ge : min (values.length - k * 32) 32 ≤ m := by omega
        have hp := hpost m hm_ge hm40
        rw [← hnb, Option.some.injEq] at hp
        rw [hp, List.getElem?_eq_none (by simp [Slice.length] at hlt; omega),
          Option.map_none, Option.getD_none]
        rfl
    · simp only [hm32, ↓reduceDIte, Array.getElem_replicate]
      have hp := hpost m (by omega) hm40
      rw [← hnb, Option.some.injEq] at hp
      rw [hp]; rfl

private theorem pack_packed40_loop0.spec (values : Slice Std.U8) (count : Std.Usize)
    (chunks : alloc.vec.Vec Node40) (idx : Std.Usize)
    (hcnt : count.val = (values.length + 39) / 40)
    (hidx : idx.val ≤ count.val)
    (hinv : chunksOf40 chunks.val =
      _root_.Array.ofFn (n := idx.val) fun k =>
        _root_.Array.ofFn (n := 40) fun off =>
          (bytes values.val)[k.val * 40 + off.val]?.getD 0) :
    merkle40.pack_packed40_loop0 values count chunks idx ⦃ r =>
      chunksOf40 r.val = packBytes40 .packed40 (bytes values.val) ⦄ := by
  unfold merkle40.pack_packed40_loop0
  spec_split
  · rename_i hlt
    have hlt_c : idx.val < count.val := by scalar_tac
    have hlt_start : idx.val * 40 < values.length := by omega
    have hmul_max : idx.val * 40 ≤ UScalar.max .Usize := by
      have := values.len.hBounds; scalar_tac
    step as ⟨ start, hstart ⟩
    step as ⟨ rem, hrem ⟩
    have htake_spec : (if rem < 40#usize then ok rem else ok 40#usize) ⦃ t =>
        t.val = min (values.length - idx.val * 40) 40 ∧ t.val ≤ 40 ∧ start.val + t.val ≤ values.length ⦄ := by
      spec_split <;> simp only [WP.spec_ok]
      · exact ⟨ by rw [Nat.min_eq_left (by scalar_tac)]; scalar_tac, by scalar_tac, by scalar_tac ⟩
      · exact ⟨ by rw [Nat.min_eq_right (by scalar_tac)]; scalar_tac, by scalar_tac, by scalar_tac ⟩
    step with htake_spec as ⟨ take, htake_eq, htake40, htake_b ⟩
    step with pack_packed40_inner.spec values start take (Array.repeat 40#usize 0#u8) 0#usize
      htake40 htake_b (by scalar_tac) (fun m hm => by scalar_tac)
      (fun m _ hm => repeat40_getElem?_pack m hm) as ⟨ node1, hpre, hpost ⟩
    have hch_len : chunks.val.length = idx.val := by
      have := congrArg _root_.Array.size hinv
      simpa [chunksOf40_size] using this
    have hpush_max : chunks.val.length < UScalar.max .Usize := by scalar_tac
    step as ⟨ chunks1, hchunks1 ⟩
    step as ⟨ idx1, hidx1 ⟩
    apply pack_packed40_loop0.spec values count chunks1 idx1 hcnt (by scalar_tac)
    have hnode_eq : bytes node1.val = _root_.Array.ofFn (n := 40) fun off =>
        (bytes values.val)[idx.val * 40 + off.val]?.getD 0 := by
      apply node_bytes_eq_chunk40 values idx.val node1
      · intro m hm; rw [← htake_eq] at hm; simpa [hstart] using hpre m hm
      · intro m hm1 hm2; rw [← htake_eq] at hm1; exact hpost m hm1 hm2
    have hch1_eq : chunksOf40 chunks1.val = chunksOf40 chunks.val ++ #[bytes node1.val] := by
      unfold chunksOf40; rw [hchunks1]; simp
    rw [hch1_eq, hinv, hnode_eq, hidx1]
    apply _root_.Array.ext
    · simp
    · intro k hk1 hk2
      by_cases hk : k < idx.val
      · rw [Array.getElem_append_left (by simp; omega)]; simp
      · have hkeq : k = idx.val := by simp at hk2; omega
        subst hkeq
        rw [Array.getElem_append_right (by simp)]; simp
  · simp only [WP.spec_ok]
    have hdone : idx.val = count.val := by scalar_tac
    rw [hinv, hdone, hcnt]
    simp only [packBytes40, packBytesWidth, show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply _root_.Array.ext
    · simp [Libssz.Proofs.bytes_size, Slice.length]
    · intro k hk1 hk2
      simp only [Array.getElem_ofFn]
termination_by count.val - idx.val
decreasing_by scalar_decr_tac

private theorem pack_padded32_loop0.spec (values : Slice Std.U8) (count : Std.Usize)
    (chunks : alloc.vec.Vec Node40) (idx : Std.Usize)
    (hcnt : count.val = (values.length + 31) / 32)
    (hidx : idx.val ≤ count.val)
    (hinv : chunksOf40 chunks.val =
      _root_.Array.ofFn (n := idx.val) fun k =>
        lift40 (_root_.Array.ofFn (n := 32) fun off =>
          (bytes values.val)[k.val * 32 + off.val]?.getD 0)) :
    merkle40.pack_padded32_40_loop0 values count chunks idx ⦃ r =>
      chunksOf40 r.val = packBytes40 .padded32 (bytes values.val) ⦄ := by
  unfold merkle40.pack_padded32_40_loop0
  spec_split
  · rename_i hlt
    have hlt_c : idx.val < count.val := by scalar_tac
    have hlt_start : idx.val * 32 < values.length := by omega
    have hmul_max : idx.val * 32 ≤ UScalar.max .Usize := by
      have := values.len.hBounds; scalar_tac
    step as ⟨ start, hstart ⟩
    step as ⟨ rem, hrem ⟩
    have htake_spec : (if rem < 32#usize then ok rem else ok 32#usize) ⦃ t =>
        t.val = min (values.length - idx.val * 32) 32 ∧ t.val ≤ 32 ∧ start.val + t.val ≤ values.length ⦄ := by
      spec_split <;> simp only [WP.spec_ok]
      · exact ⟨ by rw [Nat.min_eq_left (by scalar_tac)]; scalar_tac, by scalar_tac, by scalar_tac ⟩
      · exact ⟨ by rw [Nat.min_eq_right (by scalar_tac)]; scalar_tac, by scalar_tac, by scalar_tac ⟩
    step with htake_spec as ⟨ take, htake_eq, htake32, htake_b ⟩
    step with pack_padded32_inner.spec values start take (Array.repeat 40#usize 0#u8) 0#usize
      htake32 htake_b (by scalar_tac) (fun m hm => by scalar_tac)
      (fun m _ hm => repeat40_getElem?_pack m hm) as ⟨ node1, hpre, hpost ⟩
    have hch_len : chunks.val.length = idx.val := by
      have := congrArg _root_.Array.size hinv
      simpa [chunksOf40_size] using this
    have hpush_max : chunks.val.length < UScalar.max .Usize := by scalar_tac
    step as ⟨ chunks1, hchunks1 ⟩
    step as ⟨ idx1, hidx1 ⟩
    apply pack_padded32_loop0.spec values count chunks1 idx1 hcnt (by scalar_tac)
    have hnode_eq : bytes node1.val = lift40 (_root_.Array.ofFn (n := 32) fun off =>
        (bytes values.val)[idx.val * 32 + off.val]?.getD 0) := by
      apply node_bytes_eq_chunk32_lift values idx.val node1
      · intro m hm; rw [← htake_eq] at hm; simpa [hstart] using hpre m hm
      · intro m hm1 hm2; rw [← htake_eq] at hm1; exact hpost m hm1 hm2
    have hch1_eq : chunksOf40 chunks1.val = chunksOf40 chunks.val ++ #[bytes node1.val] := by
      unfold chunksOf40; rw [hchunks1]; simp
    rw [hch1_eq, hinv, hnode_eq, hidx1]
    apply _root_.Array.ext
    · simp
    · intro k hk1 hk2
      by_cases hk : k < idx.val
      · rw [Array.getElem_append_left (by simp; omega)]; simp
      · have hkeq : k = idx.val := by simp at hk2; omega
        subst hkeq
        rw [Array.getElem_append_right (by simp)]; simp
  · simp only [WP.spec_ok]
    have hdone : idx.val = count.val := by scalar_tac
    rw [hinv, hdone, hcnt]
    simp only [packBytes40, packBytes, bytesPerChunk]
    apply _root_.Array.ext
    · simp [Libssz.Proofs.bytes_size, Slice.length]
    · intro k hk1 hk2
      simp only [Array.getElem_map, Array.getElem_ofFn]
      rw [packBytes_chunk_eq_ofFn (bytes values.val) k]
termination_by count.val - idx.val
decreasing_by scalar_decr_tac

@[step]
theorem pack_packed40.spec (values : Slice Std.U8) :
    merkle40.pack_packed40 values ⦃ r =>
      chunksOf40 r.val = packBytes40 .packed40 (bytes values.val) ⦄ := by
  unfold merkle40.pack_packed40
  step as ⟨ count, hcount ⟩
  have hcnt : count.val = (values.length + 39) / 40 := by
    rw [hcount, Nat.ceilDiv_eq_add_pred_div]
    have : values.len.val = values.length := rfl
    omega
  exact pack_packed40_loop0.spec values count
    (alloc.vec.Vec.with_capacity Node40 count) 0#usize hcnt (by scalar_tac)
    (by simp [chunksOf40, alloc.vec.Vec.with_capacity])

@[step]
theorem pack_padded32_40.spec (values : Slice Std.U8) :
    merkle40.pack_padded32_40 values ⦃ r =>
      chunksOf40 r.val = packBytes40 .padded32 (bytes values.val) ⦄ := by
  unfold merkle40.pack_padded32_40
  step as ⟨ count, hcount ⟩
  have hcnt : count.val = (values.length + 31) / 32 := by
    rw [hcount, Nat.ceilDiv_eq_add_pred_div]
    have : values.len.val = values.length := rfl
    omega
  exact pack_padded32_loop0.spec values count
    (alloc.vec.Vec.with_capacity Node40 count) 0#usize hcnt (by scalar_tac)
    (by simp [chunksOf40, alloc.vec.Vec.with_capacity])

@[step]
theorem pack_40.spec (mode : merkle40.PackingMode40) (values : Slice Std.U8) :
    merkle40.pack_40 mode values ⦃ r =>
      chunksOf40 r.val = packBytes40 (PackingMode40.toSpec mode) (bytes values.val) ⦄ := by
  unfold merkle40.pack_40
  cases mode with
  | Padded32 => exact pack_padded32_40.spec values
  | Packed40 => exact pack_packed40.spec values

/-! ## `active_fields_word_40` for EIP-8141 progressive containers and invalid rejection -/

private theorem bit_or_pow2_sub1 (acc bit : Std.U8) (n : Nat) (hn : n < 7)
    (hacc : acc.val = 2 ^ n - 1) (hbit : bit.val = 2 ^ n) :
    (acc ||| bit).val = 2 ^ (n + 1) - 1 := by
  have hor : (acc ||| bit).val = acc.val ||| bit.val := by
    change (acc.bv ||| bit.bv).toNat = acc.bv.toNat ||| bit.bv.toNat; exact BitVec.toNat_or acc.bv bit.bv
  rw [hor, hacc, hbit]
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem af_loop_all_true (k : Std.Usize) (hk : k.val ≤ 7) (i : Std.Usize) (hi : i.val ≤ k.val)
    (acc : Std.U8) (hacc : acc.val = 2 ^ i.val - 1) :
    merkle40.active_fields_word_40_loop (Array.to_slice (Array.repeat k true))
      ((Array.repeat 40#usize 0#u8).set 0#usize acc) i ⦃ w =>
      w = (Array.repeat 40#usize 0#u8).set 0#usize
        (UScalar.ofNatCore (2 ^ k.val - 1) (by
          have : 2 ^ k.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hk
          simp; omega)) ⦄ := by
  unfold merkle40.active_fields_word_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < k.val := by scalar_tac
    have hidx_true : Slice.index_usize (Array.to_slice (Array.repeat k true)) i = ok true := by
      simp [Slice.index_usize, Array.to_slice, Array.repeat_val, hi_lt]
    rw [hidx_true, bind_ok]
    simp only [↓reduceIte]
    have hi_lt7 : i.val < 7 := by omega
    step as ⟨ imod, himod ⟩
    have himod_eq : imod.val = i.val := by rw [himod, Nat.mod_eq_of_lt (by omega)]
    step as ⟨ bit, hbit ⟩
    have hbit_eq : bit.val = 2 ^ i.val := by
      rw [hbit, himod_eq, Nat.shiftLeft_eq, Nat.one_mul]
      have h2 : 2 ^ i.val < 256 := by
        have := Nat.pow_lt_pow_right (a := 2) (by decide) (show i.val < 8 by omega)
        simpa using this
      exact Nat.mod_eq_of_lt (by simpa [U8.size, U8.numBits] using h2)
    step as ⟨ idiv, hidiv ⟩
    have hidiv_val : idiv.val = 0 := by rw [hidiv, Nat.div_eq_of_lt (by omega)]
    have hidiv0 : idiv = 0#usize := UScalar.eq_of_val_eq hidiv_val
    step as ⟨ cur, hcur ⟩
    have hcur_eq : cur = acc := by
      have h1 : cur = ((Array.repeat 40#usize 0#u8).set 0#usize acc).val[0]'(by scalar_tac) := by
        simpa [hidiv_val] using hcur
      simp [h1, Array.set_val_eq]
    simp only [lift, bind_ok]
    step as ⟨ node1, hnode1 ⟩
    step as ⟨ i1, hi1 ⟩
    have hpow_disj : (cur ||| bit).val = 2 ^ i1.val - 1 := by
      rw [hcur_eq, hi1]
      exact bit_or_pow2_sub1 acc bit i.val hi_lt7 hacc hbit_eq
    have hnode1_eq : node1 = (Array.repeat 40#usize 0#u8).set 0#usize (cur ||| bit) := by
      apply Aeneas.Std.Array.ext
      rw [hnode1, hidiv0, Array.set_val_eq, Array.set_val_eq, Array.set_val_eq, List.set_set]
    rw [hnode1_eq]
    exact af_loop_all_true k hk i1 (by omega) (cur ||| bit) hpow_disj
  · simp only [WP.spec_ok]
    have hdone : i.val = k.val := by scalar_tac
    congr 1
    apply UScalar.eq_of_val_eq
    simpa [hdone] using hacc
termination_by k.val - i.val
decreasing_by scalar_decr_tac

private theorem active_fields_word_40_all_true (k : Std.Usize) (hk1 : 1 ≤ k.val) (hk7 : k.val ≤ 7) :
    merkle40.active_fields_word_40 (Array.to_slice (Array.repeat k true)) ⦃ res =>
      ∃ w, res = .Ok w ∧
        bytes w.val = activeFieldsWord40 (List.replicate k.val true) ⦄ := by
  unfold merkle40.active_fields_word_40
  have hlen_eq : (Array.to_slice (Array.repeat k true)).len = k := by
    apply UScalar.eq_of_val_eq
    simp [Array.to_slice, Slice.len, Array.repeat_val]
  have hne : core.slice.Slice.is_empty (Array.to_slice (Array.repeat k true)) = ok false := by
    simp [core.slice.Slice.is_empty, Array.to_slice, Slice.length, Array.repeat_val]
    omega
  rw [hne, bind_ok]
  dsimp only
  rw [hlen_eq]
  have hle256 : ¬ (k > 256#usize) := by scalar_tac
  simp only [Bool.false_eq_true, hle256, ↓reduceIte]
  step as ⟨ idx, hidx ⟩
  have hlast : Slice.index_usize (Array.to_slice (Array.repeat k true)) idx = ok true := by
    have hlt : idx.val < k.val := by omega
    simp [Slice.index_usize, Array.to_slice, Array.repeat_val, hlt]
  rw [hlast, bind_ok]
  simp only [↓reduceIte]
  have hset0 : Array.repeat 40#usize 0#u8 = (Array.repeat 40#usize 0#u8).set 0#usize 0#u8 := by
    apply Aeneas.Std.Array.ext
    rw [Array.set_val_eq, Array.repeat_val, show (0#usize).val = 0 from rfl, show (40#usize).val = 40 from rfl]
    rfl
  rw [hset0]
  step with af_loop_all_true k hk7 0#usize (by scalar_tac) 0#u8 (by decide) as ⟨ w, hw ⟩
  refine ⟨ w, rfl, ?_ ⟩
  rw [hw]
  have hcheck : ∀ (b : Std.U8) (n : Nat), n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 →
      b.val = 2 ^ n - 1 →
      bytes ((Array.repeat 40#usize 0#u8).set 0#usize b).val = activeFieldsWord40 (List.replicate n true) := by
    intro b n hn hb
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : b = 1#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
    · have : b = 3#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
    · have : b = 7#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
    · have : b = 15#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
    · have : b = 31#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
    · have : b = 63#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
    · have : b = 127#u8 := UScalar.eq_of_val_eq hb; rw [this]; decide +kernel
  exact hcheck _ k.val (by omega) (by simp)

theorem mix_in_active_fields_40_all_true {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (root : Node40) (k : Std.Usize) (hk1 : 1 ≤ k.val) (hk7 : k.val ≤ 7) :
    merkle40.mix_in_active_fields_40 inst h root (Array.to_slice (Array.repeat k true)) ⦃ res =>
      ∃ r, res = .Ok r ∧
        bytes r.val = mixIn40 hash (bytes root.val) (activeFieldsWord40 (List.replicate k.val true)) ⦄ := by
  unfold merkle40.mix_in_active_fields_40
  step with active_fields_word_40_all_true k hk1 hk7 as ⟨ resw, w, hresw, hw_bytes ⟩
  rw [hresw]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hp := hl.hash_pair_40
  step with hp as ⟨ r, hr ⟩
  exact ⟨ r, rfl, by rw [hr, hw_bytes]; rfl ⟩

/-- `active_fields_word_40` rejects empty slices, lengths > 256, and trailing `false` entries. -/
theorem active_fields_word_40_rejects_invalid (af : Slice Bool)
    (hbad : af.length = 0 ∨ 256 < af.length ∨ af.val.getLast? = some false) :
    merkle40.active_fields_word_40 af ⦃ res => res = .Err .InvalidActiveFields ⦄ := by
  unfold merkle40.active_fields_word_40
  step as ⟨ b, hb ⟩
  spec_split
  · simp only [WP.spec_ok]
  · rename_i hne
    have hpos : 0 < af.length := by scalar_tac
    spec_split
    · simp only [WP.spec_ok]
    · rename_i hle
      have hle256 : af.length ≤ 256 := by scalar_tac
      have hlast : af.val.getLast? = some false := by
        rcases hbad with h0 | hgt | hl
        · omega
        · omega
        · exact hl
      step as ⟨ idx, hidx ⟩
      step as ⟨ b1, hb1 ⟩
      have hb1_false : b1 = false := by
        rw [List.getLast?_eq_getElem?] at hlast
        have hlen_pos : 0 < af.val.length := hpos
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
        have hidx_eq : idx.val = af.val.length - 1 := by
          have : af.len.val = af.val.length := rfl
          omega
        rw [hb1]
        simpa [hidx_eq] using hlast
      rw [hb1_false]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

/-! ## Basic `HashTreeRoot40` specs (`u8`, `u64`, `Uint256`, `[u8; 20]`, `[u8; 32]`) -/

private theorem packBytes40_le32 (mode : PackingMode) (bs : Bytes)
    (hpos : 0 < bs.size) (hle : bs.size ≤ 32) :
    packBytes40 mode bs = #[bs ++ _root_.Array.replicate (40 - bs.size) 0] := by
  cases mode with
  | padded32 =>
    have hcnt : (bs.size + 31) / 32 = 1 := by omega
    simp only [packBytes40, packBytes, bytesPerChunk]
    apply _root_.Array.ext
    · simp [hcnt]
    · intro k hk1 hk2
      have hk0 : k = 0 := by simp at hk1; omega
      subst hk0
      simp only [Array.getElem_map, Array.getElem_ofFn, Array.getElem_singleton]
      rw [packBytes_chunk_eq_ofFn bs 0]
      apply _root_.Array.ext
      · simp [lift40]; omega
      · intro i hi1 hi2
        have hi40 : i < 40 := by simpa [lift40] using hi1
        simp only [lift40, Array.getElem_append, Array.size_ofFn, Array.getElem_ofFn,
          Array.getElem_replicate]
        by_cases h32 : i < 32
        · simp only [h32, ↓reduceDIte, Nat.zero_mul, Nat.zero_add]
          by_cases hbs : i < bs.size
          · simp only [hbs, ↓reduceDIte, Array.getElem?_eq_getElem hbs, Option.getD_some]
          · simp only [hbs, ↓reduceDIte]; rw [Array.getElem?_eq_none (by omega), Option.getD_none]
        · have hbs : ¬ (i < bs.size) := by omega
          simp only [h32, hbs, ↓reduceDIte]
  | packed40 =>
    have hcnt : (bs.size + 39) / 40 = 1 := by omega
    simp only [packBytes40, packBytesWidth, show (40 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply _root_.Array.ext
    · simp [hcnt]
    · intro k hk1 hk2
      have hk0 : k = 0 := by simp at hk1; omega
      subst hk0
      simp only [Array.getElem_ofFn, Array.getElem_singleton]
      apply _root_.Array.ext
      · simp; omega
      · intro i hi1 hi2
        have hi40 : i < 40 := by simpa using hi1
        simp only [Array.getElem_ofFn, Array.getElem_append, Nat.zero_mul, Nat.zero_add,
          Array.getElem_replicate]
        by_cases hbs : i < bs.size
        · simp only [hbs, ↓reduceDIte, Array.getElem?_eq_getElem hbs, Option.getD_some]
        · simp only [hbs, ↓reduceDIte]; rw [Array.getElem?_eq_none (by omega), Option.getD_none]

private theorem merkleizeBounded40_singleton (hash : ByteArray → ByteArray) (c : Bytes) :
    merkleizeBounded40 hash #[c] (some 1) = .ok c := by
  simp [merkleizeBounded40, depthFor_one, subtreeRoot_zero, padded]

theorem hashTreeRoot40_uint_eq (mode : PackingMode) (hash : ByteArray → ByteArray)
    (w v : Nat) (hw : w = 1 ∨ w = 8 ∨ w = 32) (hv : v < 2 ^ (8 * w)) :
    hashTreeRoot40 mode hash (.uint w) (.uint v) =
      .ok (uintBytes w v ++ _root_.Array.replicate (40 - w) 0) := by
  have hnest : (Desc.uint w).nesting = 1 := by rfl
  have hser : serialize (.uint w) (.uint v) = .ok (uintBytes w v) := by
    have hbound : ¬ (v ≥ 2 ^ (8 * w)) := by omega
    unfold serialize
    simp [hbound]
  have hsz : (uintBytes w v).size = w := uintBytes_size w v
  have hpos : 0 < (uintBytes w v).size := by omega
  have hle : (uintBytes w v).size ≤ 32 := by omega
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  simp only [merkleLayout40, fixedLeaf40, hser, packBytes40_le32 mode _ hpos hle, hsz,
    MerkleLayout.packing, layoutChunks40At]
  exact merkleizeBounded40_singleton hash _

theorem U8.hash_tree_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (x : Std.U8) (mode : merkle40.PackingMode40) :
    U8.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40 inst x h mode ⦃ r =>
      hashTreeRoot40 (PackingMode40.toSpec mode) hash (.uint 1) (.uint x.val) = .ok (bytes r.val) ⦄ := by
  unfold U8.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40
  step as ⟨ r, hr ⟩
  rw [hashTreeRoot40_uint_eq (PackingMode40.toSpec mode) hash 1 x.val (Or.inl rfl) (by scalar_tac)]
  apply congrArg Except.ok
  have hbytes : uintBytes 1 x.val = bytes [x] := by
    rw [uintBytes_succ, uintBytes_zero, Array.append_empty]
    simp only [bytes, Libssz.Proofs.byte, List.map_cons, List.map_nil,
      Nat.mod_eq_of_lt (show x.val < 256 by scalar_tac)]
    have e : (x.val : Nat) = (UInt8.ofBitVec x.bv).toNat := rfl
    rw [e, UInt8.ofNat_toNat]
  rw [hbytes]
  symm
  have hval : r.val = [x] ++ List.replicate 39 0#u8 := by
    apply List.ext_getElem?
    intro j
    cases j with
    | zero =>
      rw [hr, Array.set_val_eq, show (0#usize).val = 0 from rfl,
        List.getElem?_set_self (by scalar_tac)]; rfl
    | succ k =>
      rw [hr, Array.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
      by_cases hk : k < 39
      · rw [repeat40_getElem?_pack (k + 1) (by omega),
          List.getElem?_append_right (by simp), List.getElem?_replicate]
        simp [hk]
      · rw [List.getElem?_eq_none (by scalar_tac),
          List.getElem?_eq_none (by simp; omega)]
  rw [hval, Libssz.Proofs.bytes_append]
  simp [bytes, Libssz.Proofs.byte]

private theorem u64_htr_loop.spec (node : Node40) (le : Array Std.U8 8#usize) (i : Std.Usize)
    (hi : i.val ≤ 8)
    (hpre : ∀ j < i.val, node.val[j]? = le.val[j]?)
    (hpost : ∀ j, i.val ≤ j → j < 40 → node.val[j]? = some 0#u8) :
    U64.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40_loop node le i ⦃ r =>
      (∀ j < 8, r.val[j]? = le.val[j]?) ∧
      (∀ j, 8 ≤ j → j < 40 → r.val[j]? = some 0#u8) ⦄ := by
  unfold U64.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40_loop
  spec_split
  · rename_i hlt
    step as ⟨ b, hb ⟩
    step as ⟨ node1, hnode1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply u64_htr_loop.spec node1 le i1 (by scalar_tac)
    · intro j hj
      rw [hnode1, Array.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [List.getElem?_set_self (by scalar_tac), hb, List.getElem?_eq_getElem (by scalar_tac)]
      · rw [List.getElem?_set_ne (Ne.symm hji)]
        exact hpre j (by omega)
    · intro j hj1 hj2
      rw [hnode1, Array.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hpost j (by omega) hj2
  · simp only [WP.spec_ok]
    have h8 : i.val = 8 := by scalar_tac
    rw [h8] at hpre hpost
    exact ⟨ hpre, hpost ⟩
termination_by 8 - i.val
decreasing_by scalar_decr_tac

theorem U64.hash_tree_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (x : Std.U64) (mode : merkle40.PackingMode40) :
    U64.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40 inst x h mode ⦃ r =>
      hashTreeRoot40 (PackingMode40.toSpec mode) hash (.uint 8) (.uint x.val) = .ok (bytes r.val) ⦄ := by
  unfold U64.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40
  simp only [lift, bind_ok]
  let le := core.num.U64.to_le_bytes x
  step with u64_htr_loop.spec (Array.repeat 40#usize 0#u8) le 0#usize (by decide)
    (fun j hj => by scalar_tac) (fun j _ hj => repeat40_getElem?_pack j hj) as ⟨ r, hpre, hpost ⟩
  rw [hashTreeRoot40_uint_eq (PackingMode40.toSpec mode) hash 8 x.val (Or.inr (Or.inl rfl)) (by scalar_tac)]
  apply congrArg Except.ok
  have hle_b : uintBytes 8 x.val = bytes le.val := (U64.bytes_to_le x).symm
  rw [hle_b]
  symm
  have hval : r.val = le.val ++ List.replicate 32 0#u8 := by
    apply List.ext_getElem?
    intro j
    by_cases h1 : j < 8
    · rw [hpre j h1, List.getElem?_append_left (by simp [le]; omega)]
    · by_cases h2 : j < 40
      · rw [hpost j (by omega) h2, List.getElem?_append_right (by simp [le]; omega),
          List.getElem?_replicate]
        simp [le]; omega
      · rw [List.getElem?_eq_none (by scalar_tac), List.getElem?_eq_none (by simp [le]; omega)]
  rw [hval, Libssz.Proofs.bytes_append]
  simp [bytes, Libssz.Proofs.byte]

theorem uintBytes_readUint_eq (bs : Bytes) (w : Nat) (hsz : bs.size = w) :
    uintBytes w (readUint bs 0 w) = bs := by
  subst hsz
  exact uintBytes_readUint bs

theorem readUint_lt_two_pow (bs : Bytes) (off n : Nat) :
    readUint bs off n < 2 ^ (8 * n) := by
  induction n generalizing off with
  | zero =>
    unfold readUint
    have h0 : (Vector.ofFn (n := 0) fun i => bs[off + i.val]?.getD 0) = #v[] :=
      Vector.ext (fun i hi => by omega)
    rw [h0]; decide
  | succ k ih =>
    have hsucc : readUint bs off (k + 1) =
        (bs[off]?.getD 0).toNat + 256 * readUint bs (off + 1) k := by
      have := readUint_succ bs off k
      simpa [Nat.add_comm] using this
    rw [hsucc]
    have h1 : (bs[off]?.getD 0).toNat < 256 := (bs[off]?.getD 0).toNat_lt
    have h2 := ih (off + 1)
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
    omega

theorem Uint256.hash_tree_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (x : merkle40.Uint256) (mode : merkle40.PackingMode40) :
    merkle40.Uint256.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40 inst x h mode ⦃ r =>
      hashTreeRoot40 (PackingMode40.toSpec mode) hash (.uint 32)
        (.uint (readUint (bytes x.val) 0 32)) = .ok (bytes r.val) ⦄ := by
  unfold merkle40.Uint256.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40
  step as ⟨ r, hr ⟩
  rw [hashTreeRoot40_uint_eq (PackingMode40.toSpec mode) hash 32 _ (Or.inr (Or.inr rfl))
    (readUint_lt_two_pow _ 0 32)]
  rw [uintBytes_readUint_eq (bytes x.val) 32 (by simp [Libssz.Proofs.bytes_size]), hr]; rfl

theorem ByteVector.hash_tree_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    {N : Std.Usize} (x : Array Std.U8 N) (mode : merkle40.PackingMode40) :
    ArrayU8N.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40 inst x h mode ⦃ r =>
      hashTreeRoot40 (PackingMode40.toSpec mode) hash (.byteVector N.val)
        (.bytes (bytes x.val)) = .ok (bytes r.val) ⦄ := by
  unfold ArrayU8N.Insts.Libssz_merkleMerkle40HashTreeRoot40.hash_tree_root_40
  simp only [lift, bind_ok]
  step as ⟨ chunks, hchunks ⟩
  step with merkleize_40.spec inst h hl (alloc.vec.Vec.deref chunks) none as ⟨ res, hres ⟩
  rcases hres with ⟨ r, rfl, hr ⟩
  simp only [WP.spec_ok]
  have hnest : (Desc.byteVector N.val).nesting = 1 := rfl
  have hsz : (bytes x.val).size = N.val := by simp [Libssz.Proofs.bytes_size]
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  simp only [merkleLayout40, hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    MerkleLayout.packing, layoutChunks40At]
  have hch_eq : chunksOf40 (alloc.vec.Vec.deref chunks).val =
      packBytes40 (PackingMode40.toSpec mode) (bytes x.val) := by
    simpa [alloc.vec.Vec.deref, Array.to_slice] using hchunks
  rw [hch_eq] at hr
  simpa [merkleizeBounded40] using hr

/-! ## EIP-8141 List Root Specs -/

private theorem serializeEach_map_ok {α : Type} (shape : Desc) (f : α → Value) (g : α → Bytes)
    (hfg : ∀ a, serialize shape (f a) = .ok (g a)) (xs : List α) :
    serializeEach shape (xs.map f) = .ok (xs.map g) := by
  have hgo : ∀ (ys : List α) (acc : List Bytes),
      serializeEachFrom shape (ys.map f) acc = .ok (acc.reverse ++ ys.map g) := by
    intro ys
    induction ys with
    | nil => intro acc; simp [serializeEachFrom]
    | cons y ys ih =>
      intro acc
      simp only [List.map_cons, serializeEachFrom, hfg y, Bind.bind, Except.bind, ih,
        List.reverse_cons, List.append_assoc, List.singleton_append]
  cases xs with
  | nil => simp [serializeEach]
  | cons x xs =>
    simp only [List.map_cons, serializeEach, hfg x, Bind.bind, Except.bind, hgo]
    simp


theorem progressive_byte_list_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : merkle40.PackingMode40) (data : Slice Std.U8) (hbound : data.length < 2 ^ 32) :
    merkle40.progressive_byte_list_root_40 inst h mode data ⦃ r =>
      hashTreeRoot40 (PackingMode40.toSpec mode) hash (.progressiveList (.uint 1) none)
        (.seq (data.val.map fun b => .uint b.val)) = .ok (bytes r.val) ⦄ := by
  unfold merkle40.progressive_byte_list_root_40
  step as ⟨ chunks, hchunks ⟩
  have hch_len : (alloc.vec.Vec.deref chunks).length < 2 ^ 30 := by
    have hsz := congrArg _root_.Array.size hchunks
    simp only [chunksOf40_size] at hsz
    have hpb : (packBytes40 (PackingMode40.toSpec mode) (bytes data.val)).size ≤
        (data.length + 31) / 32 := by
      cases mode with
      | Padded32 =>
        simp [PackingMode40.toSpec, packBytes40, packBytes, bytesPerChunk,
          Libssz.Proofs.bytes_size, Slice.length]
      | Packed40 =>
        simp [PackingMode40.toSpec, packBytes40, packBytesWidth,
          Libssz.Proofs.bytes_size, Slice.length]; omega
    have hdl : (alloc.vec.Vec.deref chunks).length = chunks.val.length := by simp [alloc.vec.Vec.deref, Slice.length]
    rw [hdl]; omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref chunks) hch_len as ⟨ root, hroot ⟩
  step with mix_in_length_40.spec inst h hl root data.len as ⟨ out, hout ⟩
  have hser : serializeEach (.uint 1) (data.val.map fun b => Value.uint b.val) =
      .ok (data.val.map fun b => #[byte b]) := by
    apply serializeEach_map_ok (.uint 1) (fun b => Value.uint b.val) (fun b => #[byte b])
    intro b
    have hfit : uintFits 1 b.val = true := by
      simp [uintFits]; scalar_tac
    simp only [serialize, hfit, ↓reduceIte, uintBytes_succ, uintBytes_zero, Array.append_empty,
      Nat.mod_eq_of_lt (show b.val < 256 by scalar_tac)]
    have e : (b.val : Nat) = (UInt8.ofBitVec b.bv).toNat := rfl
    rw [e, UInt8.ofNat_toNat]; rfl
  have hfold : (data.val.map fun b => #[byte b]).foldl (fun t p => t ++ p) #[] = bytes data.val := by
    have hgen : ∀ (acc : Bytes) (l : List Std.U8),
        (l.map fun b => #[byte b]).foldl (fun t p => t ++ p) acc = acc ++ bytes l := by
      intro acc l
      induction l generalizing acc with
      | nil => simp [bytes]
      | cons b bs ih =>
        simp only [List.map_cons, List.foldl_cons, ih]
        rw [Array.append_assoc]; congr 1
        simp [bytes]
    simpa using hgen #[] data.val
  have hnest : (Desc.progressiveList (.uint 1) none).nesting = 2 := rfl
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  simp only [merkleLayout40, boundCheck, sequenceLayout40, Desc.isBasic, ↓reduceIte, hser,
    packElements40, hfold, MerkleLayout.packing, layoutChunks40At, List.length_map]
  have hch_toList : ((alloc.vec.Vec.deref chunks).val.map fun n => bytes n.val) =
      (packBytes40 (PackingMode40.toSpec mode) (bytes data.val)).toList := by
    have hcd : (alloc.vec.Vec.deref chunks).val = chunks.val := by simp [alloc.vec.Vec.deref]
    rw [hcd, ← hchunks]; rfl
  have hdl_eq : data.len.val = data.val.length := rfl
  rw [← hch_toList, ← hroot, hout, hdl_eq]; rfl

private theorem prog_u256_inner.spec (items : Slice merkle40.Uint256)
    (raw : alloc.vec.Vec Std.U8) (i j : Std.Usize)
    (hi : i.val < items.length) (hj : j.val ≤ 32)
    (hmax : raw.val.length + (32 - j.val) ≤ UScalar.max .Usize) :
    merkle40.progressive_uint256_list_root_40_loop0_loop0 items raw i j ⦃ r =>
      r.val = raw.val ++ (items.val[i.val]'hi).val.drop j.val ⦄ := by
  unfold merkle40.progressive_uint256_list_root_40_loop0_loop0
  spec_split
  · rename_i hlt
    step as ⟨ u, hu ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ raw1, hraw1 ⟩
    step as ⟨ j1, hj1 ⟩
    apply WP.spec_mono (prog_u256_inner.spec items raw1 i j1 hi (by scalar_tac)
      (by rw [hraw1]; simp; scalar_tac))
    intro r hr
    rw [hr, hraw1, List.append_assoc]
    congr 1
    have hdrop : (items.val[i.val]'hi).val.drop j.val =
        (items.val[i.val]'hi).val[j.val]'(by scalar_tac) :: (items.val[i.val]'hi).val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons (by scalar_tac)
    rw [hdrop, hj1, hb, hu]; rfl
  · simp only [WP.spec_ok]
    have h32 : j.val = 32 := by scalar_tac
    rw [h32, List.drop_of_length_le (by scalar_tac), List.append_nil]
termination_by 32 - j.val
decreasing_by scalar_decr_tac

private theorem prog_u256_outer.spec (items : Slice merkle40.Uint256)
    (raw : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (hi : i.val ≤ items.length)
    (hbound : items.length * 32 < 2 ^ 32)
    (hraw : raw.val = (items.val.take i.val).flatMap (·.val)) :
    merkle40.progressive_uint256_list_root_40_loop0 items raw i ⦃ r =>
      r.val = items.val.flatMap (·.val) ⦄ := by
  unfold merkle40.progressive_uint256_list_root_40_loop0
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < items.length := by scalar_tac
    have hraw_len : raw.val.length = i.val * 32 := by
      rw [hraw]
      have : ∀ (l : List merkle40.Uint256), (l.flatMap (·.val)).length = l.length * 32 := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      rw [this, List.length_take, Nat.min_eq_left (by simp [Slice.length] at hi; omega)]
    have hmax : raw.val.length + 32 ≤ UScalar.max .Usize := by
      rcases System.Platform.numBits_eq with h64 | h64 <;>
        simp [UScalar.max, UScalarTy.numBits, h64] <;> omega
    step with prog_u256_inner.spec items raw i 0#usize hi_lt (by decide)
      (by simpa using hmax) as ⟨ raw1, hraw1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply prog_u256_outer.spec items raw1 i1 (by scalar_tac) hbound
    rw [hraw1, hraw, hi1, List.drop_zero]
    have hi_val : i.val < items.val.length := hi_lt
    rw [List.take_succ_eq_append_getElem hi_val, List.flatMap_append, List.flatMap_singleton]
  · simp only [WP.spec_ok]
    have hdone : i.val = items.length := by scalar_tac
    rw [hraw, hdone, List.take_of_length_le (le_refl _)]
termination_by items.length - i.val
decreasing_by scalar_decr_tac

theorem progressive_uint256_list_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : merkle40.PackingMode40) (items : Slice merkle40.Uint256)
    (hbound : items.length * 32 < 2 ^ 32) :
    merkle40.progressive_uint256_list_root_40 inst h mode items ⦃ r =>
      hashTreeRoot40 (PackingMode40.toSpec mode) hash (.progressiveList (.uint 32) none)
        (.seq (items.val.map fun u => .uint (readUint (bytes u.val) 0 32))) = .ok (bytes r.val) ⦄ := by
  unfold merkle40.progressive_uint256_list_root_40
  have hmul_max : items.length * 32 ≤ UScalar.max .Usize := by
    have hlt := hbound
    simp only [Slice.length] at hlt ⊢
    rcases System.Platform.numBits_eq with h64 | h64 <;>
      simp [UScalar.max, UScalarTy.numBits, h64] <;> omega
  step as ⟨ cap, hcap ⟩
  step with prog_u256_outer.spec items (alloc.vec.Vec.with_capacity Std.U8 cap) 0#usize
    (by scalar_tac) hbound (by simp [alloc.vec.Vec.with_capacity]) as ⟨ raw1, hraw1 ⟩
  step as ⟨ chunks, hchunks ⟩
  have hflat_len : (items.val.flatMap (·.val)).length = items.length * 32 := by
    have : ∀ (l : List merkle40.Uint256), (l.flatMap (·.val)).length = l.length * 32 := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    exact this items.val
  have hraw_len : (alloc.vec.Vec.deref raw1).length = items.length * 32 := by
    have hdl : (alloc.vec.Vec.deref raw1).val = raw1.val := by simp [alloc.vec.Vec.deref]
    simp only [Slice.length, hdl, hraw1, hflat_len]
  have hch_len : (alloc.vec.Vec.deref chunks).length < 2 ^ 30 := by
    have hsz := congrArg _root_.Array.size hchunks
    simp only [chunksOf40_size] at hsz
    have hpb : (packBytes40 (PackingMode40.toSpec mode) (bytes (alloc.vec.Vec.deref raw1).val)).size ≤
        ((alloc.vec.Vec.deref raw1).length + 31) / 32 := by
      cases mode with
      | Padded32 =>
        simp [PackingMode40.toSpec, packBytes40, packBytes, bytesPerChunk,
          Libssz.Proofs.bytes_size, Slice.length]
      | Packed40 =>
        simp [PackingMode40.toSpec, packBytes40, packBytesWidth,
          Libssz.Proofs.bytes_size, Slice.length]; omega
    have hdl : (alloc.vec.Vec.deref chunks).length = chunks.val.length := by simp [alloc.vec.Vec.deref, Slice.length]
    rw [hdl]; omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref chunks) hch_len as ⟨ root, hroot ⟩
  step with mix_in_length_40.spec inst h hl root items.len as ⟨ out, hout ⟩
  have hser_one : ∀ u : merkle40.Uint256,
      serialize (.uint 32) (Value.uint (readUint (bytes u.val) 0 32)) = .ok (bytes u.val) := by
    intro u
    have hfit : uintFits 32 (readUint (bytes u.val) 0 32) = true := by
      exact (uintFits_iff 32 _).mpr (readUint_lt_two_pow _ 0 32)
    unfold serialize
    rw [hfit]
    simp only [↓reduceIte]
    rw [uintBytes_readUint_eq (bytes u.val) 32 (by simp [Libssz.Proofs.bytes_size])]
  have hser : serializeEach (.uint 32) (items.val.map fun u => Value.uint (readUint (bytes u.val) 0 32)) =
      .ok (items.val.map fun u => bytes u.val) :=
    serializeEach_map_ok (.uint 32)
      (fun u : merkle40.Uint256 => Value.uint (readUint (bytes u.val) 0 32))
      (fun u : merkle40.Uint256 => bytes u.val) hser_one items.val
  have hfold : (items.val.map fun u => bytes u.val).foldl (fun t p => t ++ p) #[] =
      bytes (items.val.flatMap (·.val)) := by
    have hgen : ∀ (acc : Bytes) (l : List merkle40.Uint256),
        (l.map fun u => bytes u.val).foldl (fun t p => t ++ p) acc = acc ++ bytes (l.flatMap (·.val)) := by
      intro acc l
      induction l generalizing acc with
      | nil => simp [bytes]
      | cons u us ih =>
        simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, ih,
          Libssz.Proofs.bytes_append, Array.append_assoc]
    simpa using hgen #[] items.val
  have hnest : (Desc.progressiveList (.uint 32) none).nesting = 2 := rfl
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  simp only [merkleLayout40, boundCheck, sequenceLayout40, Desc.isBasic, ↓reduceIte, hser,
    packElements40, hfold, MerkleLayout.packing, layoutChunks40At, List.length_map]
  have hch_toList : ((alloc.vec.Vec.deref chunks).val.map fun n => bytes n.val) =
      (packBytes40 (PackingMode40.toSpec mode) (bytes (items.val.flatMap (·.val)))).toList := by
    have hdl : (alloc.vec.Vec.deref raw1).val = raw1.val := by simp [alloc.vec.Vec.deref]
    have hcd : (alloc.vec.Vec.deref chunks).val = chunks.val := by simp [alloc.vec.Vec.deref]
    rw [hcd, ← hraw1, ← hdl, ← hchunks]; rfl
  have hil_eq : items.len.val = items.val.length := rfl
  rw [← hch_toList, ← hroot, hout, hil_eq]; rfl

private theorem lift32_list_loop.spec (items : Slice (Array Std.U8 32#usize))
    (chunks : alloc.vec.Vec Node40) (i : Std.Usize) (hi : i.val ≤ items.length)
    (hinv : chunks.val.map (fun n => bytes n.val) =
      (items.val.take i.val).map (fun x => lift40 (bytes x.val))) :
    merkle40.progressive_bytes32_list_root_40_loop items chunks i ⦃ r =>
      r.val.map (fun n => bytes n.val) = items.val.map (fun x => lift40 (bytes x.val)) ⦄ := by
  unfold merkle40.progressive_bytes32_list_root_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < items.length := by scalar_tac
    step as ⟨ a, ha ⟩
    step as ⟨ a1, ha1 ⟩
    have hch_len : chunks.val.length = i.val := by
      have := congrArg List.length hinv
      simp only [List.length_map, List.length_take, Nat.min_eq_left (by simp [Slice.length] at hi; omega)] at this
      exact this
    have hpush_max : chunks.val.length < UScalar.max .Usize := by scalar_tac
    step as ⟨ chunks1, hchunks1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply lift32_list_loop.spec items chunks1 i1 (by scalar_tac)
    rw [hchunks1, List.map_append, List.map_singleton, hinv, ha1, hi1,
      List.take_succ_eq_append_getElem hi_lt, List.map_append, List.map_singleton, ha]
  · simp only [WP.spec_ok]
    have hdone : i.val = items.length := by scalar_tac
    rw [hinv, hdone, List.take_of_length_le (le_refl _)]
termination_by items.length - i.val
decreasing_by scalar_decr_tac

private theorem bounded_lift32_list_loop.spec (items : Slice (Array Std.U8 32#usize))
    (chunks : alloc.vec.Vec Node40) (i : Std.Usize) (hi : i.val ≤ items.length)
    (hinv : chunks.val.map (fun n => bytes n.val) =
      (items.val.take i.val).map (fun x => lift40 (bytes x.val))) :
    merkle40.bounded_bytes32_list_root_40_loop items chunks i ⦃ r =>
      r.val.map (fun n => bytes n.val) = items.val.map (fun x => lift40 (bytes x.val)) ⦄ := by
  unfold merkle40.bounded_bytes32_list_root_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < items.length := by scalar_tac
    step as ⟨ a, ha ⟩
    step as ⟨ a1, ha1 ⟩
    have hch_len : chunks.val.length = i.val := by
      have := congrArg List.length hinv
      simp only [List.length_map, List.length_take, Nat.min_eq_left (by simp [Slice.length] at hi; omega)] at this
      exact this
    have hpush_max : chunks.val.length < UScalar.max .Usize := by scalar_tac
    step as ⟨ chunks1, hchunks1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply bounded_lift32_list_loop.spec items chunks1 i1 (by scalar_tac)
    rw [hchunks1, List.map_append, List.map_singleton, hinv, ha1, hi1,
      List.take_succ_eq_append_getElem hi_lt, List.map_append, List.map_singleton, ha]
  · simp only [WP.spec_ok]
    have hdone : i.val = items.length := by scalar_tac
    rw [hinv, hdone, List.take_of_length_le (le_refl _)]
termination_by items.length - i.val
decreasing_by scalar_decr_tac

theorem hashTreeRoot40_byteVector32 (mode : PackingMode) (hash : ByteArray → ByteArray)
    (x : Array Std.U8 32#usize) :
    hashTreeRoot40At mode hash 1 (.byteVector 32) (.bytes (bytes x.val)) =
      .ok (lift40 (bytes x.val)) := by
  have hsz : (bytes x.val).size = 32 := by simp [Libssz.Proofs.bytes_size]
  unfold hashTreeRoot40At
  simp only [merkleLayout40, hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    packBytes40_le32 mode (bytes x.val) (by omega) (by omega),
    MerkleLayout.packing, layoutChunks40At]
  exact merkleizeBounded40_singleton hash _

theorem progressive_bytes32_list_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : PackingMode) (items : Slice (Array Std.U8 32#usize)) (hbound : items.length < 2 ^ 30) :
    merkle40.progressive_bytes32_list_root_40 inst h items ⦃ r =>
      hashTreeRoot40 mode hash (.progressiveList (.byteVector 32) none)
        (.seq (items.val.map fun x => .bytes (bytes x.val))) = .ok (bytes r.val) ⦄ := by
  unfold merkle40.progressive_bytes32_list_root_40
  step with lift32_list_loop.spec items (alloc.vec.Vec.with_capacity Node40 items.len) 0#usize
    (by scalar_tac) (by simp [alloc.vec.Vec.with_capacity]) as ⟨ chunks1, hch1 ⟩
  have hch_len : (alloc.vec.Vec.deref chunks1).length < 2 ^ 30 := by
    have := congrArg List.length hch1
    simp only [List.length_map] at this
    have hdl : (alloc.vec.Vec.deref chunks1).length = chunks1.val.length := by simp [alloc.vec.Vec.deref, Slice.length]
    have hil : items.length = items.val.length := rfl
    omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref chunks1) hch_len as ⟨ root, hroot ⟩
  step with mix_in_length_40.spec inst h hl root items.len as ⟨ out, hout ⟩
  have hnest : (Desc.progressiveList (.byteVector 32) none).nesting = 2 := rfl
  have hch_spec : layoutChunks40At mode hash 1
      (MerkleLayout.nesting (items.val.map fun x => some (Desc.byteVector 32, Value.bytes (bytes x.val)))
        none (some (lengthWord40 items.val.length))) =
      .ok (items.val.map fun x => lift40 (bytes x.val)).toArray := by
    unfold layoutChunks40At
    simp only [MerkleLayout.nesting]
    have hmapM : List.mapM (fun slot => match slot with
        | none => Except.ok zeroNode40
        | some (shape, value) => hashTreeRoot40At mode hash 1 shape value)
        (items.val.map fun x => some (Desc.byteVector 32, Value.bytes (bytes x.val))) =
        Except.ok (items.val.map fun x => lift40 (bytes x.val)) := by
      clear hch1 hch_len hroot hout hbound
      induction items.val with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, hashTreeRoot40_byteVector32,
          Bind.bind, Except.bind, pure, Except.pure, ih]
    erw [hmapM]
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  simp only [merkleLayout40, boundCheck, sequenceLayout40, Desc.isBasic, Bool.false_eq_true,
    ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
  rw [hch_spec]
  simp only [MerkleLayout.nesting]
  have hlen_eq : items.len.val = items.val.length := rfl
  have hcd : (alloc.vec.Vec.deref chunks1).val = chunks1.val := by simp [alloc.vec.Vec.deref]
  rw [hout, hroot, hcd, hch1, hlen_eq]

theorem bounded_bytes32_list_root_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : PackingMode) (items : Slice (Array Std.U8 32#usize)) (limit : Std.Usize)
    (hle : items.length ≤ limit.val) :
    merkle40.bounded_bytes32_list_root_40 inst h items limit ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 mode hash (.list (.byteVector 32) limit.val)
          (.seq (items.val.map fun x => .bytes (bytes x.val))) = .ok (bytes r.val) ⦄ := by
  unfold merkle40.bounded_bytes32_list_root_40
  have hngt : ¬ (items.len > limit) := by scalar_tac
  simp only [hngt, ↓reduceIte]
  step with bounded_lift32_list_loop.spec items (alloc.vec.Vec.with_capacity Node40 items.len) 0#usize
    (by scalar_tac) (by simp [alloc.vec.Vec.with_capacity]) as ⟨ chunks1, hch1 ⟩
  step with merkleize_40.spec inst h hl (alloc.vec.Vec.deref chunks1) (some limit) as ⟨ res, hres ⟩
  have hch_len : (alloc.vec.Vec.deref chunks1).length = items.length := by
    have := congrArg List.length hch1
    simp only [List.length_map] at this
    have hdl : (alloc.vec.Vec.deref chunks1).length = chunks1.val.length := by simp [alloc.vec.Vec.deref, Slice.length]
    exact hdl.trans this
  have hnot_lt : ¬ (limit.val < (alloc.vec.Vec.deref chunks1).length) := by omega
  simp only [hnot_lt, ↓reduceIte] at hres
  rcases hres with ⟨ root, rfl, hroot ⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with mix_in_length_40.spec inst h hl root items.len as ⟨ out, hout ⟩
  refine ⟨ out, rfl, ?_ ⟩
  have hnest : (Desc.list (.byteVector 32) limit.val).nesting = 2 := rfl
  have hch_spec : layoutChunks40At mode hash 1
      (MerkleLayout.nesting (items.val.map fun x => some (Desc.byteVector 32, Value.bytes (bytes x.val)))
        (some limit.val) (some (lengthWord40 items.val.length))) =
      .ok (items.val.map fun x => lift40 (bytes x.val)).toArray := by
    unfold layoutChunks40At
    simp only [MerkleLayout.nesting]
    have hmapM : List.mapM (fun slot => match slot with
        | none => Except.ok zeroNode40
        | some (shape, value) => hashTreeRoot40At mode hash 1 shape value)
        (items.val.map fun x => some (Desc.byteVector 32, Value.bytes (bytes x.val))) =
        Except.ok (items.val.map fun x => lift40 (bytes x.val)) := by
      clear hch1 hch_len hroot hout hle hngt hnot_lt
      induction items.val with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, hashTreeRoot40_byteVector32,
          Bind.bind, Except.bind, pure, Except.pure, ih]
    erw [hmapM]
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hnot_gt : ¬ (items.val.length > limit.val) := by simpa [Slice.length] using hle
  simp only [merkleLayout40, List.length_map, hnot_gt, ↓reduceIte, sequenceLayout40, Desc.isBasic,
    Bool.false_eq_true, List.map_map, Function.comp_def]
  rw [hch_spec]
  simp only [MerkleLayout.nesting]
  have hchunks_eq : chunksOf40 (alloc.vec.Vec.deref chunks1).val =
      (items.val.map fun x => lift40 (bytes x.val)).toArray := by
    have hcd : (alloc.vec.Vec.deref chunks1).val = chunks1.val := by simp [alloc.vec.Vec.deref]
    unfold chunksOf40; rw [hcd, hch1]
  rw [← hchunks_eq, hroot]
  have hlen_eq : items.len.val = items.val.length := rfl
  rw [hout, hlen_eq]

end Libssz.Merkle
