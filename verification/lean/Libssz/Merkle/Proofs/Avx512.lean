module
public import Libssz.Merkle.Proofs.WideNode
@[expose] public section

/-!
# The AVX-512 kernel

`avx512.rs` hashes sixteen pairs of nodes at a time. The theorems follow the code, function by
function, and say what each one leaves **in every lane** `l < 16`: the state and the schedule of
lane `l` are those of the hash of pair `l`, which no other lane affects. `hash_layer.spec` puts
the groups together into a layer.
-/

open Aeneas Aeneas.Std Result
open EthLib.Cryptography.Hash.Sha256
open libssz_merkle
open Libssz.Proofs (byte bytes)
open Libssz.Merkle.Wide (lane swapWord swapOrder)

namespace Libssz.Merkle.Avx512

/-! ## The operations, lane by lane -/

@[step]
theorem add.spec (x y : M512) :
    avx512.add x y ⦃ r => ∀ l, l < 16 → lane r l = lane x l + lane y l ⦄ := by
  have e : avx512.add x y = ok (Wide.add x y) := rfl
  rw [e, WP.spec_ok]
  intro l hl
  simp only [Wide.lane_eq _ _ hl, Wide.add_get]

@[step]
theorem not.spec (x : M512) : avx512.not x ⦃ r => ∀ l, l < 16 → lane r l = ~~~lane x l ⦄ := by
  have e : avx512.not x = ok (Wide.ternary 0x55 x x x) := rfl
  rw [e, WP.spec_ok]
  intro l hl
  simp only [Wide.lane_eq _ _ hl, Wide.ternary_get, Wide.ternary_not]

@[step]
theorem sub.spec (x y : M512) :
    avx512.sub x y ⦃ r => ∀ l, l < 16 → lane r l = lane x l - lane y l ⦄ := by
  unfold avx512.sub
  step as ⟨nx, hnx⟩
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  rename_i l hl
  rw [hr l hl, hs l hl, hnx l hl, Wide.not_add_not]

@[step]
theorem splat.spec (x : Std.U32) : avx512.splat x ⦃ r => ∀ l, l < 16 → lane r l = u32 x ⦄ := by
  have e : avx512.splat x = ok (Wide.splat (Int32.ofBitVec (UScalar.hcast IScalarTy.I32 x).bv)) := by
    simp only [avx512.splat, lift, bind_ok]
    rfl
  rw [e, WP.spec_ok]
  intro l hl
  rw [Wide.lane_eq _ _ hl, Wide.splat_get, cast_i32]

theorem ror_lane (R : Std.I32) (r : Nat) (x : M512) (hR : R.bv.toNat = r) (h0 : 0 < r)
    (h1 : r < 32) :
    core.core_arch.x86.avx512f._mm512_ror_epi32 R x ⦃ y =>
      ∀ l, l < 16 → lane y l = rotr (lane x l) (UInt32.ofNat r) ⦄ := by
  have e : core.core_arch.x86.avx512f._mm512_ror_epi32 R x = ok (Wide.ror R.bv.toNat x) := rfl
  rw [e, WP.spec_ok, hR]
  intro l hl
  rw [Wide.lane_eq _ _ hl, Wide.lane_eq _ _ hl, Wide.ror_get _ _ _ _ h0 h1]
  rfl

theorem srli_lane (R : Std.U32) (r : Nat) (x : M512) (hR : R.bv.toNat = r) (h1 : r < 32) :
    core.core_arch.x86.avx512f._mm512_srli_epi32 R x ⦃ y =>
      ∀ l, l < 16 → lane y l = lane x l >>> UInt32.ofNat r ⦄ := by
  have e : core.core_arch.x86.avx512f._mm512_srli_epi32 R x = ok (Wide.srli R.bv.toNat x) := rfl
  rw [e, WP.spec_ok, hR]
  intro l hl
  rw [Wide.lane_eq _ _ hl, Wide.lane_eq _ _ hl, Wide.srli_get _ _ _ _ h1]

@[step]
theorem xor3.spec (x y z : M512) :
    avx512.xor3 x y z ⦃ r => ∀ l, l < 16 → lane r l = lane x l ^^^ lane y l ^^^ lane z l ⦄ := by
  have e : avx512.xor3 x y z = ok (Wide.ternary 0x96 x y z) := rfl
  rw [e, WP.spec_ok]
  intro l hl
  simp only [Wide.lane_eq _ _ hl, Wide.ternary_get, Wide.ternary_xor]

@[step]
theorem choose.spec (x y z : M512) :
    avx512.choose x y z ⦃ r => ∀ l, l < 16 → lane r l = ch (lane x l) (lane y l) (lane z l) ⦄ := by
  have e : avx512.choose x y z = ok (Wide.ternary 0xca x y z) := rfl
  rw [e, WP.spec_ok]
  intro l hl
  simp only [Wide.lane_eq _ _ hl, Wide.ternary_get, Wide.ternary_ch]

@[step]
theorem majority.spec (x y z : M512) :
    avx512.majority x y z ⦃ r => ∀ l, l < 16 → lane r l = maj (lane x l) (lane y l) (lane z l) ⦄ := by
  have e : avx512.majority x y z = ok (Wide.ternary 0xe8 x y z) := rfl
  rw [e, WP.spec_ok]
  intro l hl
  simp only [Wide.lane_eq _ _ hl, Wide.ternary_get, Wide.ternary_maj]

@[step]
theorem big_sigma0.spec (x : M512) :
    avx512.big_sigma0 x ⦃ r => ∀ l, l < 16 → lane r l = bigSigma0 (lane x l) ⦄ := by
  unfold avx512.big_sigma0
  step with ror_lane 2#i32 2 x rfl (by decide) (by decide) as ⟨ a, ha ⟩
  step with ror_lane 13#i32 13 x rfl (by decide) (by decide) as ⟨ b, hb ⟩
  step with ror_lane 22#i32 22 x rfl (by decide) (by decide) as ⟨ c, hc ⟩
  step as ⟨ r, hr ⟩
  rename_i l hl
  rw [hr l hl, ha l hl, hb l hl, hc l hl]
  rfl

@[step]
theorem big_sigma1.spec (x : M512) :
    avx512.big_sigma1 x ⦃ r => ∀ l, l < 16 → lane r l = bigSigma1 (lane x l) ⦄ := by
  unfold avx512.big_sigma1
  step with ror_lane 6#i32 6 x rfl (by decide) (by decide) as ⟨ a, ha ⟩
  step with ror_lane 11#i32 11 x rfl (by decide) (by decide) as ⟨ b, hb ⟩
  step with ror_lane 25#i32 25 x rfl (by decide) (by decide) as ⟨ c, hc ⟩
  step as ⟨ r, hr ⟩
  rename_i l hl
  rw [hr l hl, ha l hl, hb l hl, hc l hl]
  rfl

@[step]
theorem small_sigma0.spec (x : M512) :
    avx512.small_sigma0 x ⦃ r => ∀ l, l < 16 → lane r l = smallSigma0 (lane x l) ⦄ := by
  unfold avx512.small_sigma0
  step with ror_lane 7#i32 7 x rfl (by decide) (by decide) as ⟨ a, ha ⟩
  step with ror_lane 18#i32 18 x rfl (by decide) (by decide) as ⟨ b, hb ⟩
  step with srli_lane 3#u32 3 x rfl (by decide) as ⟨ c, hc ⟩
  step as ⟨ r, hr ⟩
  rename_i l hl
  rw [hr l hl, ha l hl, hb l hl, hc l hl]
  rfl

@[step]
theorem small_sigma1.spec (x : M512) :
    avx512.small_sigma1 x ⦃ r => ∀ l, l < 16 → lane r l = smallSigma1 (lane x l) ⦄ := by
  unfold avx512.small_sigma1
  step with ror_lane 17#i32 17 x rfl (by decide) (by decide) as ⟨ a, ha ⟩
  step with ror_lane 19#i32 19 x rfl (by decide) (by decide) as ⟨ b, hb ⟩
  step with srli_lane 10#u32 10 x rfl (by decide) as ⟨ c, hc ⟩
  step as ⟨ r, hr ⟩
  rename_i l hl
  rw [hr l hl, ha l hl, hb l hl, hc l hl]
  rfl

@[step]
theorem swap_bytes.spec (x : M512) :
    avx512.swap_bytes x ⦃ r => ∀ l, l < 16 → lane r l = swapWord (lane x l) ⦄ := by
  have h : avx512.swap_bytes x = ok (Wide.shuffleBytes x (Wide.broadcast128 swapOrder)) := by
    simp only [avx512.swap_bytes, core.core_arch.x86.sse2._mm_set_epi32,
      core.core_arch.x86.avx512f._mm512_broadcast_i32x4, bind_ok]
    rfl
  rw [h]
  simp only [WP.spec_ok]
  intro l hl
  rw [Wide.lane_eq _ _ hl, Wide.lane_eq _ _ hl, Wide.shuffle_swap]

/-- Inserting a half as block `b`: that block is the half, and the others are unchanged. -/
theorem insert_lane (imm : Std.I32) (b : Nat) (x : M512) (v : M128) (h : imm.bv.toNat = b)
    (hb : b < 4) :
    core.core_arch.x86.avx512f._mm512_inserti32x4 imm x v ⦃ r => ∀ q w, q < 4 → w < 4 →
      lane r (4 * q + w) = if q = b then lane v w else lane x (4 * q + w) ⦄ := by
  simp only [core.core_arch.x86.avx512f._mm512_inserti32x4, _mm512_inserti32x4, WP.spec_ok, h]
  intro q w hq hw
  rw [Wide.lane_ofFn _ _ (by omega)]
  simp only [show (4 * q + w) / 4 = q by omega, show (4 * q + w) % 4 = w by omega,
    Nat.mod_eq_of_lt hb]
  rw [Wide.lane_eq x _ (by omega)]
  rfl

/-- The rows of four pairs: block `q` is the half of node `i + 8 * q`. -/
@[step]
theorem row.spec (nodes : Slice Node) (i half : Std.Usize) (zero : Node)
    (hi : i.val < 16) (hh : half.val < 2) :
    avx512.row nodes i half zero ⦃ r => ∀ q w, q < 4 → w < 4 →
      swapWord (lane r (4 * q + w)) =
        wordAt ((nodeAt nodes.val zero (i.val + 8 * q)).val.map byte)
          (16 * half.val + 4 * w) ⦄ := by
  unfold avx512.row
  step as ⟨ a, ha ⟩
  step as ⟨ v, hv ⟩
  simp only [core.core_arch.x86.avx512f._mm512_zextsi128_si512, bind_ok]
  have hx : ∀ w, w < 4 → lane (_mm512_zextsi128_si512 v) (4 * 0 + w) = lane v w := by
    intro w hw
    rw [_mm512_zextsi128_si512, Wide.lane_ofFn _ _ (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [ite_eq_left hw]
  step as ⟨ i1, hi1 ⟩
  step as ⟨ a1, ha1 ⟩
  step as ⟨ v1, hv1 ⟩
  step with insert_lane 1#i32 1 _ v1 rfl (by decide) as ⟨ x1, hx1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ a2, ha2 ⟩
  step as ⟨ v2, hv2 ⟩
  step with insert_lane 2#i32 2 _ v2 rfl (by decide) as ⟨ x2, hx2 ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ a3, ha3 ⟩
  step as ⟨ v3, hv3 ⟩
  apply WP.spec_mono (insert_lane 3#i32 3 x2 v3 rfl (by decide))
  intro r hr q w hq hw
  rw [hr q w hq hw, hx2 q w hq hw, hx1 q w hq hw]
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl | rfl | rfl
  · simp only [ite_false, OfNat.zero_ne_ofNat, zero_ne_one]
    rw [hx w hw, hv w hw, ha]
    rfl
  · simp only [ite_false, ite_true, OfNat.one_ne_ofNat]
    rw [hv1 w hw, ha1, hi1]
  · simp only [Nat.reduceEqDiff, ite_false, ite_true]
    rw [hv2 w hw, ha2, hi2]
  · simp only [ite_true]
    rw [hv3 w hw, ha3, hi3]

/-- Block `q` of a vector of digests, as sixteen bytes to store. -/
theorem extract_lane (imm : Std.I32) (q : Nat) (x : M512) (h : imm.bv.toNat = q) (hq : q < 4) :
    core.core_arch.x86.avx512f._mm512_extracti32x4_epi32 imm x ⦃ r =>
      ∀ w, w < 4 → lane r w = lane x (4 * q + w) ⦄ := by
  simp only [core.core_arch.x86.avx512f._mm512_extracti32x4_epi32, _mm512_extracti32x4_epi32, WP.spec_ok,
    h, Nat.mod_eq_of_lt hq]
  intro w hw
  rw [Wide.block, Wide.lane_ofFn _ _ hw]

/-! ## Four vectors -/

/-- Lane `l` of the four vectors, as four words. -/
def quad (q : avx512.Quad) (l : Nat) : M128 :=
  #v[lane q.x0 l, lane q.x1 l, lane q.x2 l, lane q.x3 l]

/-- Lane `l` of the working variables. -/
def state (abcd efgh : avx512.Quad) (l : Nat) : State :=
  ⟨lane abcd.x0 l, lane abcd.x1 l, lane abcd.x2 l, lane abcd.x3 l,
    lane efgh.x0 l, lane efgh.x1 l, lane efgh.x2 l, lane efgh.x3 l⟩

/-- Lane `l` of the sixteen current schedule words. -/
def window (s : avx512.Stream) (l : Nat) : Window :=
  ⟨lane s.w0.x0 l, lane s.w0.x1 l, lane s.w0.x2 l, lane s.w0.x3 l,
    lane s.w1.x0 l, lane s.w1.x1 l, lane s.w1.x2 l, lane s.w1.x3 l,
    lane s.w2.x0 l, lane s.w2.x1 l, lane s.w2.x2 l, lane s.w2.x3 l,
    lane s.w3.x0 l, lane s.w3.x1 l, lane s.w3.x2 l, lane s.w3.x3 l⟩

@[step]
theorem splat_quad.spec (k : Array Std.U32 4#usize) :
    avx512.splat_quad k ⦃ r => ∀ l, l < 16 → quad r l = rowOf k.val ⦄ := by
  unfold avx512.splat_quad
  step as ⟨ i, hi ⟩
  step as ⟨ a, ha ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ b, hb ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ c, hc ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ d, hd ⟩
  intro l hl
  simp only [quad, ha l hl, hb l hl, hc l hl, hd l hl, rowOf, hi, hi1, hi2, hi3]
  simp

@[step]
theorem add_quad.spec (x y : avx512.Quad) :
    avx512.add_quad x y ⦃ r => ∀ l, l < 16 → quad r l = _mm_add_epi32 (quad x l) (quad y l) ⦄ := by
  unfold avx512.add_quad
  step as ⟨ a, ha ⟩
  step as ⟨ b, hb ⟩
  step as ⟨ c, hc ⟩
  step as ⟨ d, hd ⟩
  intro l hl
  simp only [quad, ha l hl, hb l hl, hc l hl, hd l hl, add_lanes]
  rfl

@[step]
theorem copy_quad.spec (x : avx512.Quad) : avx512.copy_quad x ⦃ r => r = x ⦄ := by
  simp [avx512.copy_quad]

/-- The transposition, in both directions: word `j` of lane `4 * q + r` is lane `4 * q + j` of
vector `r`. -/
def IsTransposed (r m : avx512.Quad) : Prop :=
  ∀ q, q < 4 → quad r (4 * q) = blockOf m.x0 q ∧ quad r (4 * q + 1) = blockOf m.x1 q ∧
    quad r (4 * q + 2) = blockOf m.x2 q ∧ quad r (4 * q + 3) = blockOf m.x3 q

@[step]
theorem transpose.spec (m : avx512.Quad) : avx512.transpose m ⦃ r => IsTransposed r m ⦄ := by
  obtain ⟨a, b, c, d⟩ := m
  let t : avx512.Quad :=
    { x0 := Wide.unpackLo64 (Wide.unpackLo32 a b) (Wide.unpackLo32 c d)
      x1 := Wide.unpackHi64 (Wide.unpackLo32 a b) (Wide.unpackLo32 c d)
      x2 := Wide.unpackLo64 (Wide.unpackHi32 a b) (Wide.unpackHi32 c d)
      x3 := Wide.unpackHi64 (Wide.unpackHi32 a b) (Wide.unpackHi32 c d) }
  have e : avx512.transpose ⟨a, b, c, d⟩ = ok t := by
    simp only [avx512.transpose, core.core_arch.x86.avx512f._mm512_unpacklo_epi32,
      core.core_arch.x86.avx512f._mm512_unpacklo_epi64,
      core.core_arch.x86.avx512f._mm512_unpackhi_epi32,
      core.core_arch.x86.avx512f._mm512_unpackhi_epi64, bind_ok, t]
    rfl
  rw [e, WP.spec_ok]
  intro q hq
  have h (r : Nat) (hr : r < 4) := Wide.transpose_get a b c d q r hr (by omega)
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero, ite_true, Nat.reduceEqDiff, ite_false, Nat.succ_ne_self] at h0 h1 h2 h3
  simp only [t, quad, blockOf, h0, h1, h2, h3]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- The transposition undone: block `q` of vector `r` is lane `4 * q + r` of what was
transposed. -/
theorem IsTransposed.block {t m : avx512.Quad} (h : IsTransposed t m) (q : Nat) (hq : q < 4) :
    blockOf t.x0 q = quad m (4 * q) ∧ blockOf t.x1 q = quad m (4 * q + 1) ∧
      blockOf t.x2 q = quad m (4 * q + 2) ∧ blockOf t.x3 q = quad m (4 * q + 3) := by
  have h' := h q hq
  simp only [quad, blockOf, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h' ⊢
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩, d0, d1, d2, d3⟩ := h'
  exact ⟨⟨a0, b0, c0, d0⟩, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, a3, b3, c3, d3⟩

/-! ## Reading the group -/

/-- Four words of every pair `l`: those of a half of node `2 * l + side`. -/
@[step]
theorem load_quad.spec (nodes : Slice Node) (side half : Std.Usize) (zero : Node)
    (hs : side.val < 2) (hh : half.val < 2) :
    avx512.load_quad nodes side half zero ⦃ r => ∀ l, l < 16 →
      quad r l = quadAt ((nodeAt nodes.val zero (2 * l + side.val)).val.map byte)
        (16 * half.val) ⦄ := by
  unfold avx512.load_quad
  step as ⟨ r0, hr0 ⟩
  step as ⟨ s0, hs0 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ r1, hr1 ⟩
  step as ⟨ s1, hs1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ r2, hr2 ⟩
  step as ⟨ s2, hs2 ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ r3, hr3 ⟩
  step as ⟨ s3, hs3 ⟩
  have key : ∀ (i : Std.Usize) (v s : M512) (q : Nat), q < 4 →
      (∀ q w, q < 4 → w < 4 → swapWord (lane v (4 * q + w)) =
        wordAt ((nodeAt nodes.val zero (i.val + 8 * q)).val.map byte) (16 * half.val + 4 * w)) →
      (∀ l, l < 16 → lane s l = swapWord (lane v l)) →
      blockOf s q = quadAt ((nodeAt nodes.val zero (i.val + 8 * q)).val.map byte)
        (16 * half.val) := by
    intro i v s q hq hv hs
    simp only [blockOf, quadAt]
    rw [hs _ (by omega), hs _ (by omega), hs _ (by omega), hs _ (by omega), hv q 1 hq (by decide),
      hv q 2 hq (by decide), hv q 3 hq (by decide), ← Nat.add_zero (4 * q), hv q 0 hq (by decide)]
    rfl
  step as ⟨ t, ht ⟩
  rename_i l hl
  obtain ⟨t0, t1, t2, t3⟩ := ht (l / 4) (by omega)
  have hr : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  rcases hr with e | e | e | e
  · rw [show l = 4 * (l / 4) by omega, t0, key side r0 s0 _ (by omega) hr0 hs0]
    congr 4; omega
  · rw [show l = 4 * (l / 4) + 1 by omega, t1, key i1 r1 s1 _ (by omega) hr1 hs1]
    congr 4; omega
  · rw [show l = 4 * (l / 4) + 2 by omega, t2, key i2 r2 s2 _ (by omega) hr2 hs2]
    congr 4; omega
  · rw [show l = 4 * (l / 4) + 3 by omega, t3, key i3 r3 s3 _ (by omega) hr3 hs3]
    congr 4; omega

/-- The state from its two halves. -/
theorem state_eq (abcd efgh : avx512.Quad) (l : Nat) (s : State)
    (h : quad abcd l = #v[s.a, s.b, s.c, s.d]) (h' : quad efgh l = #v[s.e, s.f, s.g, s.h]) :
    state abcd efgh l = s := by
  simp only [quad, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h h'
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6, h7⟩ := h'
  simp only [state, h0, h1, h2, h3, h4, h5, h6, h7]

theorem initial_abcd :
    rowOf x86.INITIAL_ABCD.val = #v[initial.a, initial.b, initial.c, initial.d] := by
  unfold x86.INITIAL_ABCD
  decide +kernel

theorem initial_efgh :
    rowOf x86.INITIAL_EFGH.val = #v[initial.e, initial.f, initial.g, initial.h] := by
  unfold x86.INITIAL_EFGH
  decide +kernel

theorem window_eq (s : avx512.Stream) (l : Nat) (w : Window) (h0 : quad s.w0 l = quad0 w)
    (h1 : quad s.w1 l = quad1 w) (h2 : quad s.w2 l = quad2 w) (h3 : quad s.w3 l = quad3 w) :
    window s l = w := by
  simp only [quad, quad0, quad1, quad2, quad3, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq,
    and_true] at h0 h1 h2 h3
  simp only [window, h0, h1, h2, h3]

@[step]
theorem start.spec (nodes : Slice Node) (zero : Node) :
    avx512.start nodes zero ⦃ s => ∀ l, l < 16 → state s.abcd s.efgh l = initial ∧
      window s l = pairWindow (nodeAt nodes.val zero (2 * l))
        (nodeAt nodes.val zero (2 * l + 1)) ⦄ := by
  unfold avx512.start
  step as ⟨ a, ha ⟩
  step as ⟨ e, he ⟩
  step as ⟨ q0, h0 ⟩
  step as ⟨ q1, h1 ⟩
  step as ⟨ q2, h2 ⟩
  step as ⟨ q3, h3 ⟩
  intro l hl
  obtain ⟨p0, p1, p2, p3⟩ := pairWindow_quads (nodeAt nodes.val zero (2 * l))
    (nodeAt nodes.val zero (2 * l + 1))
  refine ⟨state_eq _ _ _ _ (by rw [ha l hl, initial_abcd]) (by rw [he l hl, initial_efgh]),
    window_eq _ _ _ ?_ ?_ ?_ ?_⟩
  · rw [p0]; exact h0 l hl
  · rw [p1]; exact h1 l hl
  · rw [p2]; exact h2 l hl
  · rw [p3]; exact h3 l hl

/-! ## Rounds -/

@[step]
theorem round.spec (a b c d e f g h wk : M512) :
    avx512.round a b c d e f g h wk ⦃ a' e' => ∀ l, l < 16 →
      (⟨lane a' l, lane a l, lane b l, lane c l, lane e' l, lane e l, lane f l, lane g l⟩ : State) =
        laneRound ⟨lane a l, lane b l, lane c l, lane d l, lane e l, lane f l, lane g l, lane h l⟩
          (lane wk l) ⦄ := by
  unfold avx512.round
  step as ⟨ v0, h0 ⟩
  step as ⟨ v1, h1 ⟩
  step as ⟨ v2, h2 ⟩
  step as ⟨ v3, h3 ⟩
  step as ⟨ v4, h4 ⟩
  step as ⟨ next, hnext ⟩
  step as ⟨ t1, ht1 ⟩
  step as ⟨ v5, h5 ⟩
  step as ⟨ v6, h6 ⟩
  step as ⟨ v7, h7 ⟩
  step as ⟨ v8, h8 ⟩
  intro l hl
  -- Taking `d` out of the new `e` leaves `T1`.
  have hsub : ∀ d x ch s1 : UInt32, d + x + ch + s1 - d = x + ch + s1 := by
    intro d x ch s1
    rw [show d + x + ch + s1 = x + ch + s1 + d by ac_rfl, UInt32.add_sub_cancel]
  simp only [h8 l hl, h7 l hl, h6 l hl, h5 l hl, ht1 l hl, hnext l hl, h4 l hl, h3 l hl, h2 l hl,
    h1 l hl, h0 l hl, hsub, laneRound, State.mk.injEq, and_true]
  constructor <;> ac_rfl

/-- What four rounds leave, with the sums of their words and constants in `wk`. -/
@[step]
theorem padding_rounds.spec (abcd efgh : avx512.Quad) (k : Array Std.U32 4#usize) :
    avx512.padding_rounds abcd efgh k ⦃ abcd' efgh' => ∀ l, l < 16 →
      state abcd' efgh' l = quadStep (state abcd efgh l) (rowOf k.val) ⦄ := by
  unfold avx512.padding_rounds
  step as ⟨ i, hi ⟩
  step as ⟨ k0, hk0 ⟩
  step as ⟨ a1, e1, h1 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ k1, hk1 ⟩
  step as ⟨ a2, e2, h2 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ k2, hk2 ⟩
  step as ⟨ a3, e3, h3 ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ k3, hk3 ⟩
  step as ⟨ a4, e4, h4 ⟩
  intro l hl
  have e0 := h1 l hl
  have e1' := h2 l hl
  have e2' := h3 l hl
  have e3' := h4 l hl
  rw [e0] at e1'
  rw [e1'] at e2'
  rw [e2'] at e3'
  simp only [state]
  rw [e3', hk0 l hl, hk1 l hl, hk2 l hl, hk3 l hl, hi, hi1, hi2, hi3]
  simp [quadStep, rowOf]

@[step]
theorem four_rounds.spec (abcd efgh w : avx512.Quad) (k : Array Std.U32 4#usize) :
    avx512.four_rounds abcd efgh w k ⦃ abcd' efgh' => ∀ l, l < 16 →
      state abcd' efgh' l =
        quadStep (state abcd efgh l) (_mm_add_epi32 (quad w l) (rowOf k.val)) ⦄ := by
  unfold avx512.four_rounds
  step as ⟨ i, hi ⟩
  step as ⟨ k0, hk0 ⟩
  step as ⟨ s0, hs0 ⟩
  step as ⟨ a1, e1, h1 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ k1, hk1 ⟩
  step as ⟨ s1, hs1 ⟩
  step as ⟨ a2, e2, h2 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ k2, hk2 ⟩
  step as ⟨ s2, hs2 ⟩
  step as ⟨ a3, e3, h3 ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ k3, hk3 ⟩
  step as ⟨ s3, hs3 ⟩
  step as ⟨ a4, e4, h4 ⟩
  intro l hl
  have e0 := h1 l hl
  have e1' := h2 l hl
  have e2' := h3 l hl
  have e3' := h4 l hl
  rw [e0] at e1'
  rw [e1'] at e2'
  rw [e2'] at e3'
  simp only [state]
  rw [e3', hs0 l hl, hs1 l hl, hs2 l hl, hs3 l hl, hk0 l hl, hk1 l hl, hk2 l hl, hk3 l hl,
    hi, hi1, hi2, hi3, add_lanes]
  simp [quadStep, rowOf, quad]

@[step]
theorem next_word.spec (w16 w15 w7 w2 : M512) :
    avx512.next_word w16 w15 w7 w2 ⦃ r => ∀ l, l < 16 →
      lane r l = lane w16 l + smallSigma0 (lane w15 l) + lane w7 l + smallSigma1 (lane w2 l) ⦄ := by
  unfold avx512.next_word
  step as ⟨ a, ha ⟩
  step as ⟨ b, hb ⟩
  step as ⟨ c, hc ⟩
  step as ⟨ d, hd ⟩
  step as ⟨ r, hr ⟩
  rename_i l hl
  rw [hr l hl, hc l hl, hb l hl, ha l hl, hd l hl]

theorem K_get (q : Nat) (h : q < 16) (a : Array Std.U32 4#usize)
    (ha : a = shani.K.val[q]'(by simpa using h)) : rowOf a.val = Krow q := by
  rw [ha, ← K_row q h, getElem!_pos shani.K.val q (by simpa using h)]

theorem PAD_WK_get (q : Nat) (h : q < 16) (a : Array Std.U32 4#usize)
    (ha : a = shani.PAD_WK.val[q]'(by simpa using h)) :
    rowOf a.val = rowOf (shani.PAD_WK.val[q]!).val := by
  rw [ha, getElem!_pos shani.PAD_WK.val q (by simpa using h)]

theorem quad_w0 (s : avx512.Stream) (l : Nat) : quad s.w0 l = quad0 (window s l) := rfl
theorem quad_w1 (s : avx512.Stream) (l : Nat) : quad s.w1 l = quad1 (window s l) := rfl
theorem quad_w2 (s : avx512.Stream) (l : Nat) : quad s.w2 l = quad2 (window s l) := rfl
theorem quad_w3 (s : avx512.Stream) (l : Nat) : quad s.w3 l = quad3 (window s l) := rfl

/-- Four rounds and the next four schedule words. -/
@[step]
theorem scheduled_quad.spec (s : avx512.Stream) (q : Std.Usize) (h : q.val < 16) :
    avx512.scheduled_quad s q ⦃ r => ∀ l, l < 16 →
      state r.abcd r.efgh l = quadStep (state s.abcd s.efgh l)
        (_mm_add_epi32 (quad0 (window s l)) (Krow q.val)) ∧
      window r l = next4 (window s l) ⦄ := by
  unfold avx512.scheduled_quad
  step as ⟨ k, hk ⟩
  step as ⟨ abcd, efgh, hs ⟩
  step as ⟨ x0, h0 ⟩
  step as ⟨ x1, h1 ⟩
  step as ⟨ x2, h2 ⟩
  step as ⟨ x3, h3 ⟩
  intro l hl
  constructor
  · rw [hs l hl, K_get q.val h k hk, ← quad_w0]
  · simp only [window, h3 l hl, h2 l hl, h1 l hl, h0 l hl]
    rfl

/-- Adding the previous hash value, in one lane. -/
theorem feed_quads (abcd efgh abcd' efgh' : avx512.Quad) (l : Nat) (s : State)
    (h : quad abcd' l = _mm_add_epi32 (quad abcd l) #v[s.a, s.b, s.c, s.d])
    (h' : quad efgh' l = _mm_add_epi32 (quad efgh l) #v[s.e, s.f, s.g, s.h]) :
    state abcd' efgh' l = feed s (state abcd efgh l) := by
  apply state_eq
  · rw [h, add_lanes]
    simp only [quad, state, feed, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, UInt32.add_comm]
  · rw [h', add_lanes]
    simp only [quad, state, feed, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, UInt32.add_comm]

/-- The last 16 rounds of the block and the addition of the initial value. -/
@[step]
theorem finish_block.spec (s : avx512.Stream) :
    avx512.finish_block s ⦃ abcd efgh => ∀ l, l < 16 →
      state abcd efgh l =
        feed initial (rounds (Kfrom 48) (window s l) (state s.abcd s.efgh l)) ⦄ := by
  unfold avx512.finish_block
  step as ⟨ k0, hk0 ⟩
  step as ⟨ a0, e0, h0 ⟩
  step as ⟨ k1, hk1 ⟩
  step as ⟨ a1, e1, h1 ⟩
  step as ⟨ k2, hk2 ⟩
  step as ⟨ a2, e2, h2 ⟩
  step as ⟨ k3, hk3 ⟩
  step as ⟨ a3, e3, h3 ⟩
  step as ⟨ i0, hi0 ⟩
  step as ⟨ r0, hr0 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ r1, hr1 ⟩
  intro l hl
  have hfin : state a3 e3 l = rounds (Kfrom 48) (window s l) (state s.abcd s.efgh l) := by
    rw [rounds_last, h3 l hl, h2 l hl, h1 l hl, h0 l hl, K_get 12 (by decide) k0 hk0,
      K_get 13 (by decide) k1 hk1, K_get 14 (by decide) k2 hk2, K_get 15 (by decide) k3 hk3,
      quad_w0, quad_w1, quad_w2, quad_w3]
  rw [← hfin]
  exact feed_quads a3 e3 r0 r1 l initial (by rw [hr0 l hl, hi0 l hl, initial_abcd])
    (by rw [hr1 l hl, hi1 l hl, initial_efgh])

/-- The first 48 rounds of the first block: the ones that still compute the schedule. -/
theorem hash_pairs_loop.spec (s : avx512.Stream) (turn : Std.Usize) (ht : turn.val ≤ 3) :
    avx512.hash_pairs_loop s turn ⦃ r => ∀ l, l < 16 →
      rounds (Kfrom (4 * (4 * turn.val))) (window s l) (state s.abcd s.efgh l)
        = rounds (Kfrom 48) (window r l) (state r.abcd r.efgh l) ⦄ := by
  unfold avx512.hash_pairs_loop
  spec_split
  · step as ⟨ i, hi ⟩
    step as ⟨ s1, h1 ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ s2, h2 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ s3, h3 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ s4, h4 ⟩
    step as ⟨ turn1, hturn1 ⟩
    apply WP.spec_mono (hash_pairs_loop.spec s4 turn1 (by scalar_tac))
    intro r hr l hl
    rw [rounds_turn (4 * turn.val) (by scalar_tac), ← hr l hl]
    obtain ⟨p1, w1⟩ := h1 l hl
    obtain ⟨p2, w2⟩ := h2 l hl
    obtain ⟨p3, w3⟩ := h3 l hl
    obtain ⟨p4, w4⟩ := h4 l hl
    rw [p4, w4, p3, w3, p2, w2, p1, w1, hi1, hi2, hi3, hi, hturn1,
      show 4 * (turn.val + 1) = 4 * turn.val + 4 by omega]
  · simp only [WP.spec_ok]
    have h3 : turn.val = 3 := by scalar_tac
    intro l hl
    rw [h3]
termination_by 3 - turn.val
decreasing_by scalar_decr_tac

/-- The 64 rounds of the padding block. -/
theorem padding_block_loop.spec (abcd efgh : avx512.Quad) (turn : Std.Usize) (ht : turn.val ≤ 4) :
    avx512.padding_block_loop abcd efgh turn ⦃ abcd' efgh' => ∀ l, l < 16 →
      state abcd' efgh' l =
        rounds (Kfrom (4 * (4 * turn.val))) (padW (4 * turn.val)) (state abcd efgh l) ⦄ := by
  unfold avx512.padding_block_loop
  spec_split
  · step as ⟨ i, hi ⟩
    step as ⟨ k0, hk0 ⟩
    step as ⟨ a1, e1, h1 ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ k1, hk1 ⟩
    step as ⟨ a2, e2, h2 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ k2, hk2 ⟩
    step as ⟨ a3, e3, h3 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ k3, hk3 ⟩
    step as ⟨ a4, e4, h4 ⟩
    step as ⟨ turn1, hturn1 ⟩
    apply WP.spec_mono (padding_block_loop.spec a4 e4 turn1 (by scalar_tac))
    intro ⟨r0, r1⟩ hr l hl
    have hr' : state r0 r1 l = _ := hr l hl
    show state r0 r1 l = _
    rw [hr', pad_turn (4 * turn.val) (by scalar_tac), h4 l hl, h3 l hl, h2 l hl, h1 l hl,
      PAD_WK_get i.val (by scalar_tac) k0 hk0, PAD_WK_get i1.val (by scalar_tac) k1 hk1,
      PAD_WK_get i2.val (by scalar_tac) k2 hk2, PAD_WK_get i3.val (by scalar_tac) k3 hk3,
      hi1, hi2, hi3, hi, hturn1, show 4 * (turn.val + 1) = 4 * turn.val + 4 by omega]
  · simp only [WP.spec_ok]
    have h4 : turn.val = 4 := by scalar_tac
    intro l hl
    rw [h4]
    rfl
termination_by 4 - turn.val
decreasing_by scalar_decr_tac

/-! ## The digests -/

/-- Half of the digest of lane `l`, from the block that holds it. -/
theorem half_swapped (m : avx512.Quad) (x f : M512) (v : M128) (q l : Nat) (hq : q < 4)
    (hx : blockOf x q = quad m l) (hf : ∀ l, l < 16 → lane f l = swapWord (lane x l))
    (hv : ∀ w, w < 4 → lane v w = lane f (4 * q + w)) :
    IsSwapped v (lane m.x0 l) (lane m.x1 l) (lane m.x2 l) (lane m.x3 l) := by
  simp only [quad, blockOf, Vector.mk.injEq, Array.mk.injEq, List.cons.injEq, and_true] at hx
  obtain ⟨h0, h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv 0 (by decide), hf _ (by omega), Nat.add_zero, h0]
  · rw [hv 1 (by decide), hf _ (by omega), h1]
  · rw [hv 2 (by decide), hf _ (by omega), h2]
  · rw [hv 3 (by decide), hf _ (by omega), h3]

/-- The digests of the group: that of lane `l` in position `l`. -/
@[step]
theorem digests.spec (abcd efgh : avx512.Quad) :
    avx512.digests abcd efgh ⦃ r => ∀ l, l < 16 →
      (r.val[l]?.map fun n => bytes n.val) = some (digest (state abcd efgh l)).data ⦄ := by
  unfold avx512.digests
  step as ⟨ first, hf ⟩
  step as ⟨ last, hla ⟩
  step as ⟨ f0, hf0 ⟩
  step as ⟨ l0, hl0 ⟩
  step as ⟨ f1, hf1 ⟩
  step as ⟨ l1, hl1 ⟩
  step as ⟨ f2, hf2 ⟩
  step as ⟨ l2, hl2 ⟩
  step as ⟨ f3, hf3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with extract_lane 0#i32 0 f0 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 0#i32 0 l0 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 0)
    ⟨half_swapped abcd _ _ u 0 0 (by decide) (hf.block 0 (by decide)).1 hf0 hu,
      half_swapped efgh _ _ v 0 0 (by decide) (hla.block 0 (by decide)).1 hl0 hv⟩
    as ⟨ n0, hn0 ⟩
  clear hu hv
  step with extract_lane 0#i32 0 f1 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 0#i32 0 l1 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 1)
    ⟨half_swapped abcd _ _ u 0 1 (by decide) (hf.block 0 (by decide)).2.1 hf1 hu,
      half_swapped efgh _ _ v 0 1 (by decide) (hla.block 0 (by decide)).2.1 hl1 hv⟩
    as ⟨ n1, hn1 ⟩
  clear hu hv
  step with extract_lane 0#i32 0 f2 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 0#i32 0 l2 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 2)
    ⟨half_swapped abcd _ _ u 0 2 (by decide) (hf.block 0 (by decide)).2.2.1 hf2 hu,
      half_swapped efgh _ _ v 0 2 (by decide) (hla.block 0 (by decide)).2.2.1 hl2 hv⟩
    as ⟨ n2, hn2 ⟩
  clear hu hv
  step with extract_lane 0#i32 0 f3 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 0#i32 0 l3 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 3)
    ⟨half_swapped abcd _ _ u 0 3 (by decide) (hf.block 0 (by decide)).2.2.2 hf3 hu,
      half_swapped efgh _ _ v 0 3 (by decide) (hla.block 0 (by decide)).2.2.2 hl3 hv⟩
    as ⟨ n3, hn3 ⟩
  clear hu hv
  step with extract_lane 1#i32 1 f0 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 1#i32 1 l0 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 4)
    ⟨half_swapped abcd _ _ u 1 4 (by decide) (hf.block 1 (by decide)).1 hf0 hu,
      half_swapped efgh _ _ v 1 4 (by decide) (hla.block 1 (by decide)).1 hl0 hv⟩
    as ⟨ n4, hn4 ⟩
  clear hu hv
  step with extract_lane 1#i32 1 f1 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 1#i32 1 l1 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 5)
    ⟨half_swapped abcd _ _ u 1 5 (by decide) (hf.block 1 (by decide)).2.1 hf1 hu,
      half_swapped efgh _ _ v 1 5 (by decide) (hla.block 1 (by decide)).2.1 hl1 hv⟩
    as ⟨ n5, hn5 ⟩
  clear hu hv
  step with extract_lane 1#i32 1 f2 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 1#i32 1 l2 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 6)
    ⟨half_swapped abcd _ _ u 1 6 (by decide) (hf.block 1 (by decide)).2.2.1 hf2 hu,
      half_swapped efgh _ _ v 1 6 (by decide) (hla.block 1 (by decide)).2.2.1 hl2 hv⟩
    as ⟨ n6, hn6 ⟩
  clear hu hv
  step with extract_lane 1#i32 1 f3 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 1#i32 1 l3 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 7)
    ⟨half_swapped abcd _ _ u 1 7 (by decide) (hf.block 1 (by decide)).2.2.2 hf3 hu,
      half_swapped efgh _ _ v 1 7 (by decide) (hla.block 1 (by decide)).2.2.2 hl3 hv⟩
    as ⟨ n7, hn7 ⟩
  clear hu hv
  step with extract_lane 2#i32 2 f0 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 2#i32 2 l0 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 8)
    ⟨half_swapped abcd _ _ u 2 8 (by decide) (hf.block 2 (by decide)).1 hf0 hu,
      half_swapped efgh _ _ v 2 8 (by decide) (hla.block 2 (by decide)).1 hl0 hv⟩
    as ⟨ n8, hn8 ⟩
  clear hu hv
  step with extract_lane 2#i32 2 f1 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 2#i32 2 l1 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 9)
    ⟨half_swapped abcd _ _ u 2 9 (by decide) (hf.block 2 (by decide)).2.1 hf1 hu,
      half_swapped efgh _ _ v 2 9 (by decide) (hla.block 2 (by decide)).2.1 hl1 hv⟩
    as ⟨ n9, hn9 ⟩
  clear hu hv
  step with extract_lane 2#i32 2 f2 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 2#i32 2 l2 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 10)
    ⟨half_swapped abcd _ _ u 2 10 (by decide) (hf.block 2 (by decide)).2.2.1 hf2 hu,
      half_swapped efgh _ _ v 2 10 (by decide) (hla.block 2 (by decide)).2.2.1 hl2 hv⟩
    as ⟨ n10, hn10 ⟩
  clear hu hv
  step with extract_lane 2#i32 2 f3 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 2#i32 2 l3 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 11)
    ⟨half_swapped abcd _ _ u 2 11 (by decide) (hf.block 2 (by decide)).2.2.2 hf3 hu,
      half_swapped efgh _ _ v 2 11 (by decide) (hla.block 2 (by decide)).2.2.2 hl3 hv⟩
    as ⟨ n11, hn11 ⟩
  clear hu hv
  step with extract_lane 3#i32 3 f0 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 3#i32 3 l0 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 12)
    ⟨half_swapped abcd _ _ u 3 12 (by decide) (hf.block 3 (by decide)).1 hf0 hu,
      half_swapped efgh _ _ v 3 12 (by decide) (hla.block 3 (by decide)).1 hl0 hv⟩
    as ⟨ n12, hn12 ⟩
  clear hu hv
  step with extract_lane 3#i32 3 f1 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 3#i32 3 l1 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 13)
    ⟨half_swapped abcd _ _ u 3 13 (by decide) (hf.block 3 (by decide)).2.1 hf1 hu,
      half_swapped efgh _ _ v 3 13 (by decide) (hla.block 3 (by decide)).2.1 hl1 hv⟩
    as ⟨ n13, hn13 ⟩
  clear hu hv
  step with extract_lane 3#i32 3 f2 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 3#i32 3 l2 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 14)
    ⟨half_swapped abcd _ _ u 3 14 (by decide) (hf.block 3 (by decide)).2.2.1 hf2 hu,
      half_swapped efgh _ _ v 3 14 (by decide) (hla.block 3 (by decide)).2.2.1 hl2 hv⟩
    as ⟨ n14, hn14 ⟩
  clear hu hv
  step with extract_lane 3#i32 3 f3 rfl (by decide) as ⟨ u, hu ⟩
  step with extract_lane 3#i32 3 l3 rfl (by decide) as ⟨ v, hv ⟩
  step with node.spec u v (state abcd efgh 15)
    ⟨half_swapped abcd _ _ u 3 15 (by decide) (hf.block 3 (by decide)).2.2.2 hf3 hu,
      half_swapped efgh _ _ v 3 15 (by decide) (hla.block 3 (by decide)).2.2.2 hl3 hv⟩
    as ⟨ n15, hn15 ⟩
  clear hu hv
  intro l hl
  have hd : ∀ (n : Node) (l : Nat), bytes n.val = (digest (state abcd efgh l)).data →
      ((some n).map fun n => bytes n.val) = some (digest (state abcd efgh l)).data :=
    fun n l h => congrArg some h
  interval_cases l
  · exact hd n0 0 hn0
  · exact hd n1 1 hn1
  · exact hd n2 2 hn2
  · exact hd n3 3 hn3
  · exact hd n4 4 hn4
  · exact hd n5 5 hn5
  · exact hd n6 6 hn6
  · exact hd n7 7 hn7
  · exact hd n8 8 hn8
  · exact hd n9 9 hn9
  · exact hd n10 10 hn10
  · exact hd n11 11 hn11
  · exact hd n12 12 hn12
  · exact hd n13 13 hn13
  · exact hd n14 14 hn14
  · exact hd n15 15 hn15

/-- **The group.** Digest `l` is the specification's `combine` of nodes `2 * l` and
`2 * l + 1`, with `zero_hash` in place of the ones past the end. -/
@[step]
theorem hash_pairs.spec (nodes : Slice Node) (zero : Node) :
    avx512.hash_pairs nodes zero ⦃ r => ∀ l, l < 16 →
      (r.val[l]?.map fun n => bytes n.val) =
        some (EthLib.Serialization.Ssz.combine (bytes (nodeAt nodes.val zero (2 * l)).val)
          (bytes (nodeAt nodes.val zero (2 * l + 1)).val)) ⦄ := by
  unfold avx512.hash_pairs avx512.padding_block
  step as ⟨ s, hs ⟩
  step with hash_pairs_loop.spec s 0#usize (by decide) as ⟨ s1, h1 ⟩
  step as ⟨ a0, e0, h0 ⟩
  step as ⟨ q, hq ⟩
  step as ⟨ q1, hq1 ⟩
  subst hq hq1
  step with padding_block_loop.spec _ _ 0#usize (by decide) as ⟨ a1, e1, h2 ⟩
  step as ⟨ a2, ha2 ⟩
  step as ⟨ e2, he2 ⟩
  step as ⟨ r, hr ⟩
  rename_i l hl
  rw [hr l hl, combine_eq]
  congr 3
  obtain ⟨hs0, hw0⟩ := hs l hl
  have h1' := h1 l hl
  have h2' := h2 l hl
  have h0' := h0 l hl
  rw [hs0, hw0] at h1'
  rw [← h1'] at h0'
  rw [h0'] at h2'
  have hadd : state a2 e2 l = feed (state q q1 l) (state a1 e1 l) :=
    feed_quads a1 e1 a2 e2 l (state q q1 l) (ha2 l hl) (he2 l hl)
  rw [hadd, h2', h0']
  rfl

/-! ## The layer -/

/-- Storing the group: the slots `k` to `end - 1` take the first parents. -/
theorem store_loop.spec (level : Slice Node) (k : Std.Usize) (parents : Array Node 16#usize)
    («end» j : Std.Usize) (hk : k.val ≤ «end».val) (hend : «end».val ≤ level.length)
    (hj : j.val + («end».val - k.val) ≤ 16) :
    avx512.hash_layer_loop0_loop0 level k parents «end» j ⦃ level' k' =>
      k' = «end» ∧ level'.length = level.length ∧
      (∀ i, k.val ≤ i → i < «end».val → level'.val[i]? = parents.val[j.val + (i - k.val)]?) ∧
      (∀ i, i < k.val ∨ «end».val ≤ i → level'.val[i]? = level.val[i]?) ⦄ := by
  unfold avx512.hash_layer_loop0_loop0
  spec_split
  · step as ⟨ a, ha ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ k1, hk1 ⟩
    step as ⟨ j1, hj1 ⟩
    have hsl : s.length = level.length := by rw [hs]; simp
    have hsv : s.val = level.val.set k.val a := by rw [hs]; simp
    apply WP.spec_mono (store_loop.spec s k1 parents «end» j1 (by scalar_tac)
      (by rw [hsl]; exact hend) (by scalar_tac))
    intro ⟨ level', k' ⟩ ⟨ he, hl, hin, hout ⟩
    refine ⟨ he, hl.trans hsl, ?_, ?_ ⟩
    · intro i h1 h2
      by_cases hik : i = k.val
      · have hlen : k.val < level.val.length := by scalar_tac
        rw [hout i (Or.inl (by omega)), hsv, hik, List.getElem?_set_self hlen, Nat.sub_self,
          Nat.add_zero]
        exact (getElem?_of_eq parents.val j.val j.val (by scalar_tac) a ha rfl).symm
      · rw [hin i (by omega) h2]
        congr 1
        omega
    · intro i hi
      have hik : k.val ≠ i := by scalar_tac
      rw [hout i (by scalar_tac), hsv, List.getElem?_set_ne hik]
  · simp only [WP.spec_ok]
    have hke : k.val = «end».val := by scalar_tac
    exact ⟨ UScalar.eq_of_val_eq hke, rfl, fun i h1 h2 => by omega, fun i _ => rfl ⟩
termination_by «end».val - k.val
decreasing_by scalar_decr_tac

/-- The loop over the groups. It reads from `src`, the layer below as it was at the start: when
hashing in place, what has not been read yet is still intact. -/
theorem hash_layer_loop.spec (below level : Slice Node) (in_place : Bool) (zero : Node)
    (min total k : Std.Usize) (src : List Node) (hmin : 0 < min.val)
    (hlen : (sourceOf in_place below level).length = src.length)
    (hsrc : ∀ j, k.val ≤ j → (sourceOf in_place below level).val[j]? = src[j]?)
    (htotal : 2 * total.val ≤ src.length + 1)
    (hk : k.val ≤ total.val) (hlevel : total.val ≤ level.length) :
    avx512.hash_layer_loop0 below level in_place zero min total k ⦃ k' level' =>
      level'.length = level.length ∧ k.val ≤ k'.val ∧ k'.val ≤ total.val ∧
      (∀ j, k.val ≤ j → j < k'.val →
        (level'.val[j]?.map fun n => bytes n.val) = some (parentOf src zero j)) ∧
      (∀ j, j < k.val ∨ k'.val ≤ j → level'.val[j]? = level.val[j]?) ⦄ := by
  unfold avx512.hash_layer_loop0
  step as ⟨ i, hi ⟩
  spec_split
  · rename_i him
    simp only [source_eq, bind_ok]
    have hkt : k.val < total.val := by scalar_tac
    have hsl : (sourceOf in_place below level).val.length = src.length := hlen
    step as ⟨ i1, hi1 ⟩
    have hidx : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := i1 }
        (sourceOf in_place below level) = ok ((sourceOf in_place below level).drop i1) := by
      simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      rw [ite_eq_left (by simp only [Slice.length]; omega)]
    rw [hidx, bind_ok]
    step as ⟨ parents, hp ⟩
    have hpar : ∀ l, l < 16 →
        (parents.val[l]?.map fun n => bytes n.val) = some (parentOf src zero (k.val + l)) := by
      intro l hl
      have hn : ∀ t, nodeAt ((sourceOf in_place below level).drop i1).val zero t
          = src[2 * k.val + t]?.getD zero := by
        intro t
        rw [nodeAt, ← hsrc _ (by omega)]
        simp [Slice.drop, List.getElem?_drop, hi1]
      rw [hp l hl, hn, hn, parentOf, show 2 * (k.val + l) = 2 * k.val + 2 * l by omega,
        show 2 * k.val + 2 * l + 1 = 2 * k.val + (2 * l + 1) by omega]
    have hends : (if i > avx512.LANES then k + avx512.LANES else ok total) ⦃ e =>
        k.val < e.val ∧ e.val ≤ total.val ∧ e.val ≤ k.val + 16 ⦄ := by
      have hL : avx512.LANES.val = 16 := by simp [avx512.LANES]
      split
      · step as ⟨ e, he ⟩
        scalar_tac
      · simp only [WP.spec_ok]
        scalar_tac
    step with hends as ⟨ e, he1, he2, he3 ⟩
    step with store_loop.spec level k parents e 0#usize (by omega) (by omega)
      (by scalar_tac) as ⟨ level1, k1, hk1, hl1, hin, hout ⟩
    subst hk1
    apply WP.spec_mono (hash_layer_loop.spec below level1 in_place zero min total k1 src hmin
      (by rw [sourceOf_length in_place below level level1 hl1]; exact hlen)
      (by
        intro j hj
        rw [sourceOf_getElem? in_place below level level1 j (hout j (Or.inr hj))]
        exact hsrc j (by omega))
      htotal he2 (by omega))
    intro ⟨ k', level' ⟩ ⟨ hl', hkk, hkt', hpar', hrest ⟩
    refine ⟨ hl'.trans hl1, by omega, hkt', ?_, ?_ ⟩
    · intro j h1 h2
      by_cases hj : j < k1.val
      · rw [hrest j (Or.inl hj), hin j h1 hj, Nat.zero_add,
          hpar _ (by omega), show k.val + (j - k.val) = j by omega]
      · exact hpar' j (by omega) h2
    · intro j hj
      rw [hrest j (by omega), hout j (by omega)]
  · simp only [WP.spec_ok]
    exact ⟨ rfl, Nat.le_refl _, hk, fun j h1 h2 => by omega, fun j _ => rfl ⟩
termination_by total.val - k.val
decreasing_by scalar_decr_tac

/-- **The groups of a layer.** `hash_layer` leaves in the first `k` slots of `level`, for the `k`
that it returns, the parents according to the specification, and does not touch the others. It
does not fail. -/
@[step]
theorem hash_layer.spec (below level : Slice Node) (in_place : Bool) (zero : Node)
    (min : Std.Usize) (hmin : 0 < min.val)
    (h : (sourceOf in_place below level).length / 2 +
      (sourceOf in_place below level).length % 2 ≤ level.length) :
    avx512.hash_layer below level in_place zero min ⦃ k level' =>
      level'.length = level.length ∧
      k.val ≤ (sourceOf in_place below level).length / 2 +
        (sourceOf in_place below level).length % 2 ∧
      (∀ j, j < k.val → (level'.val[j]?.map fun n => bytes n.val) =
        some (parentOf (sourceOf in_place below level).val zero j)) ∧
      (∀ j, k.val ≤ j → level'.val[j]? = level.val[j]?) ⦄ := by
  unfold avx512.hash_layer
  simp only [source_eq, bind_ok]
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ total, ht ⟩
  have hlenv : (Slice.len (sourceOf in_place below level)).val =
      (sourceOf in_place below level).length := by simp
  apply WP.spec_mono (hash_layer_loop.spec below level in_place zero min total 0#usize
    (sourceOf in_place below level).val hmin rfl (fun _ _ => rfl)
    (by simp only [Slice.length] at *; omega) (Nat.zero_le _) (by omega))
  intro ⟨ k, level' ⟩ ⟨ hl, _, hkt, hpar, hrest ⟩
  exact ⟨ hl, by omega, fun j hj => hpar j (Nat.zero_le _) hj, fun j hj => hrest j (Or.inr hj) ⟩

end Libssz.Merkle.Avx512
