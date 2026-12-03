module

public import Kraken.X64.Semantics

public section

/-!
# Facts about Kraken's vector helpers

Kraken's x64 semantics (`Kraken/X64/Semantics.lean`) describes the SSE and SHA instructions
with three helpers on bit vectors: `BitVec.lane` (one lane of a vector), `BitVec.ofLanes` (a
vector from its lanes) and `BitVec.packedBinOp` (an operation applied lane by lane). This file
proves what each one computes, lane by lane. Nothing here mentions libssz.
-/

namespace Libssz.KrakenCrossCheck

/-- Bit `j` of `ofLanes w c f` is bit `j % c` of lane `j / c`, for the `w / c` whole lanes. -/
theorem getLsbD_ofLanes {w c : Nat} (hc : 0 < c) (f : Nat → BitVec c) (j : Nat) :
    (BitVec.ofLanes w c f).getLsbD j =
      (decide (j < w) && decide (j / c < w / c) && (f (j / c)).getLsbD (j % c)) := by
  unfold BitVec.ofLanes
  generalize w / c = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    rcases Nat.lt_trichotomy (j / c) n with h | h | h
    · have h' : j < c * n := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hc).mp h
      have h'' : j / c < n + 1 := by omega
      simp [h, h', h'']
    · subst h
      have h1 : c * (j / c) ≤ j := Nat.mul_div_le j c
      have h2 : j - c * (j / c) = j % c := by rw [Nat.mod_def]
      have h3 : ¬ j < c * (j / c) := by omega
      by_cases hw : j < w
      · have h4 : j % c < w := by have := Nat.mod_le j c; omega
        simp [h2, h3, hw, h4]
      · simp [hw]
    · have h1 : c ≤ j - c * n := by
        have : (n + 1) * c ≤ j := (Nat.le_div_iff_mul_le hc).mp h
        rw [Nat.add_mul, Nat.mul_comm n c] at this; omega
      have h2 : ¬ j / c < n := by omega
      have h3 : ¬ j / c < n + 1 := by omega
      simp [h2, h3, BitVec.getLsbD_of_ge _ _ h1]

/-! ## 128 bits as four 32-bit lanes -/

theorem lane32_ofLanes (f : Nat → BitVec 32) (l : Nat) (hl : l < 4) :
    (BitVec.ofLanes 128 32 f).lane 32 l = f l := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 : (32 * l + k) / 32 = l := by omega
  have h2 : (32 * l + k) % 32 = k := by omega
  have h3 : 32 * l + k < 128 := by omega
  rw [BitVec.lane, BitVec.getLsbD_extractLsb', getLsbD_ofLanes (by decide), h1, h2]
  simp [hk, h3, hl]

/-- Two 128-bit vectors with the same four 32-bit lanes are equal. -/
theorem ext_lanes32 {x y : BitVec 128} (h : ∀ l, l < 4 → x.lane 32 l = y.lane 32 l) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (·.getLsbD (j % 32)) (h (j / 32) (by omega))
  have e : 32 * (j / 32) + j % 32 = j := by omega
  have e2 : j % 32 < 32 := by omega
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', e, e2, decide_true, Bool.true_and] at this
  exact this

/-! ## 128 bits as sixteen bytes -/

theorem lane8_ofLanes (f : Nat → BitVec 8) (i : Nat) (hi : i < 16) :
    (BitVec.ofLanes 128 8 f).lane 8 i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 : (8 * i + k) / 8 = i := by omega
  have h2 : (8 * i + k) % 8 = k := by omega
  have h3 : 8 * i + k < 128 := by omega
  rw [BitVec.lane, BitVec.getLsbD_extractLsb', getLsbD_ofLanes (by decide), h1, h2]
  simp [hk, h3, hi]

/-- Two 128-bit vectors with the same sixteen bytes are equal. -/
theorem ext_lanes8 {x y : BitVec 128} (h : ∀ i, i < 16 → x.lane 8 i = y.lane 8 i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (·.getLsbD (j % 8)) (h (j / 8) (by omega))
  have e : 8 * (j / 8) + j % 8 = j := by omega
  have e2 : j % 8 < 8 := by omega
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', e, e2, decide_true, Bool.true_and] at this
  exact this

/-- Byte `i` is byte `i % 4` of the 32-bit lane `i / 4`. -/
theorem lane8_eq_lane32 (x : BitVec 128) (i : Nat) (hi : i < 16) :
    x.lane 8 i = (x.lane 32 (i / 4)).extractLsb' (8 * (i % 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 : 8 * (i % 4) + k < 32 := by omega
  have h2 : 32 * (i / 4) + (8 * (i % 4) + k) = 8 * i + k := by omega
  have _ := hi
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hk, h1, h2, decide_true, Bool.true_and]

/-! ## `packedBinOp` works lane by lane -/

theorem lane_drop {w : Nat} (c i : Nat) (a : BitVec w) :
    (a.drop c).lane c i = a.lane c (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.lane, BitVec.drop, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  have e : c + (c * i + k) = c * (i + 1) + k := by rw [Nat.mul_succ]; omega
  rw [e]
  by_cases h : c * i + k < w - c
  · simp [h]
  · have : w ≤ c * (i + 1) + k := by rw [Nat.mul_succ]; omega
    simp [h, BitVec.getLsbD_of_ge _ _ this]

theorem lane_packedBinOp_succ {c w : Nat} (hc : 0 < c) (op : BitVec c → BitVec c → BitVec c)
    (a b : BitVec w) (hw : c ≤ w) (l : Nat) :
    (BitVec.packedBinOp c op a b).lane c (l + 1) =
      (BitVec.packedBinOp c op (a.drop c) (b.drop c)).lane c l := by
  have hw' : ¬ (c = 0 ∨ w < c) := by omega
  rw [BitVec.packedBinOp]
  simp only [hw', ↓reduceDIte]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
  have e1 : ¬ c * (l + 1) + k < c := by rw [Nat.mul_succ]; omega
  have e2 : c * (l + 1) + k - c = c * l + k := by rw [Nat.mul_succ]; omega
  simp only [e1, ↓reduceIte, e2]
  by_cases hlt : c * (l + 1) + k < w
  · simp [hlt]
  · have : w - c ≤ c * l + k := by rw [Nat.mul_succ] at hlt; omega
    simp [hlt, BitVec.getLsbD_of_ge _ _ this]

/-- Lane `l` of `packedBinOp c op a b` is `op` of lane `l` of `a` and of `b`, for every whole
lane. -/
theorem lane_packedBinOp {c : Nat} (hc : 0 < c) (op : BitVec c → BitVec c → BitVec c) (l : Nat) :
    ∀ {w : Nat} (a b : BitVec w), (l + 1) * c ≤ w →
      (BitVec.packedBinOp c op a b).lane c l = op (a.lane c l) (b.lane c l) := by
  induction l with
  | zero =>
    intro w a b h
    have hw : ¬ (c = 0 ∨ w < c) := by omega
    rw [BitVec.packedBinOp]
    simp only [hw, ↓reduceDIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hkw : k < w := by omega
    simp [BitVec.lane, BitVec.take, BitVec.getLsbD_append, hk, hkw]
  | succ l ih =>
    intro w a b h
    have hcw : c ≤ w := by
      have : c ≤ (l + 1 + 1) * c := Nat.le_mul_of_pos_left c (by omega)
      omega
    have h' : (l + 1) * c ≤ w - c := by rw [Nat.succ_mul] at h; omega
    rw [lane_packedBinOp_succ hc op a b hcw, ih _ _ h', lane_drop, lane_drop]

end Libssz.KrakenCrossCheck
