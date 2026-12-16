module
public import Libssz.Eip8526.Proofs.Basic
public import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
@[expose] public section

/-!
# The permutation: `keccak_f1600` is EthLib's Keccak-f[1600]

`crates/ssz-merkle/src/keccak40.rs` keeps the state in 25 named `u64` lanes, `a_{x + 5y}`, as
EthLib's `EthLib.Cryptography.Hash.Keccak.State` does, and writes theta, rho, pi, chi and iota
with the same lane formulas. A lane of the Aeneas model (`Std.U64`) is EthLib's `UInt64` with the
same 64 bits (`lane`), and a state is EthLib's lane by lane (`toE`).

Each step mapping of the Rust code is EthLib's on that state; with the round constants, which
the kernel compares with EthLib's table, so is a round; and the loop of 24 rounds is EthLib's
`rounds 0 24`, which is `keccakF`.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526

namespace Libssz.Eip8526.Keccak

/-- A lane of the Rust code as EthLib's `UInt64`: the same 64 bits. -/
def lane (x : Std.U64) : UInt64 := ⟨x.bv⟩

/-- EthLib's `UInt64` as a lane of the Rust code. -/
def unlane (u : UInt64) : Std.U64 := ⟨u.toBitVec⟩

theorem unlane_lane (x : Std.U64) : unlane (lane x) = x := rfl
theorem lane_unlane (u : UInt64) : lane (unlane u) = u := rfl

theorem lane_xor (x y : Std.U64) : lane (x ^^^ y) = lane x ^^^ lane y := rfl

/-- EthLib's rotation by `0 < n < 64` moves bit `z` to bit `z + n`. -/
theorem rotl_toBitVec (u : UInt64) (n : Nat) (h0 : 0 < n) (h1 : n < 64) :
    (EthLib.Cryptography.Hash.Keccak.rotl u (UInt64.ofNat n)).toBitVec =
      u.toBitVec <<< n ||| u.toBitVec >>> (64 - n) := by
  simp only [EthLib.Cryptography.Hash.Keccak.rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  have ha : (UInt64.toBitVec (UInt64.ofNat n) % 64).toNat = n := by
    simp [BitVec.toNat_umod]; omega
  have hb : ((UInt64.toBitVec (64 - UInt64.ofNat n)) % 64).toNat = 64 - n := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub]; omega
  rw [ha, hb]

/-- **`rotl`**: a rotation of the Rust code by `0 < n < 64` does not overflow and is EthLib's
`rotl`. -/
theorem rotl_eq (v : Std.U64) (n : Std.U32) (h0 : 0 < n.val) (h1 : n.val < 64) :
    keccak40.rotl v n =
      ok (unlane (EthLib.Cryptography.Hash.Keccak.rotl (lane v) (UInt64.ofNat n.val))) := by
  unfold keccak40.rotl
  have h64 : (64#u32 - n) = ok ⟨BitVec.ofNat _ (64 - n.val)⟩ := by
    show UScalar.sub _ _ = _
    simp only [UScalar.sub]
    have : ¬ (64#u32 : Std.U32).val < n.val := by simp; omega
    simp only [this, ↓reduceIte]
    rfl
  simp only [HShiftLeft.hShiftLeft, HShiftRight.hShiftRight, UScalar.shiftLeft_UScalar,
    UScalar.shiftRight_UScalar, UScalar.shiftLeft, UScalar.shiftRight, h64]
  have hn : n.val < UScalarTy.U64.numBits := by simp only [UScalarTy.numBits]; omega
  have hv : (⟨BitVec.ofNat _ (64 - n.val)⟩ : Std.U32).val = 64 - n.val := by
    simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]; omega
  have hm : 64 - n.val < UScalarTy.U64.numBits := by simp only [UScalarTy.numBits]; omega
  simp only [hn, hv, hm, ↓reduceIte, bind_ok]
  show ok (⟨v.bv.shiftLeft n.val ||| v.bv.ushiftRight (64 - n.val)⟩ : Std.U64) = _
  simp only [unlane, rotl_toBitVec (lane v) n.val h0 h1]
  rfl

/-- The Rust state as EthLib's: lane by lane. -/
def toE (a : keccak40.State) : EthLib.Cryptography.Hash.Keccak.State :=
  ⟨lane a.a0, lane a.a1, lane a.a2, lane a.a3, lane a.a4, lane a.a5, lane a.a6, lane a.a7, lane a.a8, lane a.a9, lane a.a10, lane a.a11, lane a.a12, lane a.a13, lane a.a14, lane a.a15, lane a.a16, lane a.a17, lane a.a18, lane a.a19, lane a.a20, lane a.a21, lane a.a22, lane a.a23, lane a.a24⟩

/-- EthLib's state as the Rust one. -/
def ofE (A : EthLib.Cryptography.Hash.Keccak.State) : keccak40.State :=
  { a0 := unlane A.a0,
    a1 := unlane A.a1,
    a2 := unlane A.a2,
    a3 := unlane A.a3,
    a4 := unlane A.a4,
    a5 := unlane A.a5,
    a6 := unlane A.a6,
    a7 := unlane A.a7,
    a8 := unlane A.a8,
    a9 := unlane A.a9,
    a10 := unlane A.a10,
    a11 := unlane A.a11,
    a12 := unlane A.a12,
    a13 := unlane A.a13,
    a14 := unlane A.a14,
    a15 := unlane A.a15,
    a16 := unlane A.a16,
    a17 := unlane A.a17,
    a18 := unlane A.a18,
    a19 := unlane A.a19,
    a20 := unlane A.a20,
    a21 := unlane A.a21,
    a22 := unlane A.a22,
    a23 := unlane A.a23,
    a24 := unlane A.a24 }

theorem ofE_toE (a : keccak40.State) : ofE (toE a) = a := rfl
theorem toE_ofE (A : EthLib.Cryptography.Hash.Keccak.State) : toE (ofE A) = A := rfl

theorem toE_inj {a b : keccak40.State} (h : toE a = toE b) : a = b := by
  rw [← ofE_toE a, h, ofE_toE]

/-- **theta**, FIPS 202 §3.2.1. -/
theorem theta_eq (a : keccak40.State) :
    keccak40.theta a = ok (ofE (EthLib.Cryptography.Hash.Keccak.theta (toE a))) := by
  simp (disch := decide) only [keccak40.theta, lift, bind_ok, rotl_eq]
  congr 1

/-- **rho**, FIPS 202 §3.2.2. The Rust code leaves lane 0 as it is; EthLib rotates it by 0. -/
theorem rho_eq (a : keccak40.State) :
    keccak40.rho a = ok (ofE (EthLib.Cryptography.Hash.Keccak.rho (toE a))) := by
  simp (disch := decide) only [keccak40.rho, bind_ok, rotl_eq]
  congr 1
  apply toE_inj
  rw [toE_ofE]
  simp only [toE, EthLib.Cryptography.Hash.Keccak.rho, lane_unlane,
    EthLib.Cryptography.Hash.Keccak.rotl_zero]
  rfl

/-- **pi**, FIPS 202 §3.2.3. -/
theorem pi_eq (a : keccak40.State) :
    keccak40.pi a = ok (ofE (EthLib.Cryptography.Hash.Keccak.pi (toE a))) := by
  simp only [keccak40.pi]
  rfl

/-- **chi**, FIPS 202 §3.2.4. -/
theorem chi_eq (a : keccak40.State) :
    keccak40.chi a = ok (ofE (EthLib.Cryptography.Hash.Keccak.chi (toE a))) := by
  simp only [keccak40.chi, lift, bind_ok]
  rfl

/-- **A round**, FIPS 202 §3.3, with a round constant equal to EthLib's for the round. -/
theorem round_eq (rc : Std.U64) (a : keccak40.State)
    (ir : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS)
    (h : lane rc = EthLib.Cryptography.Hash.Keccak.RC[ir]) :
    keccak40.round rc a = ok (ofE (EthLib.Cryptography.Hash.Keccak.round ir (toE a))) := by
  simp only [keccak40.round, theta_eq, rho_eq, pi_eq, chi_eq, bind_ok, keccak40.iota, lift,
    toE_ofE]
  congr 1
  apply toE_inj
  rw [toE_ofE]
  simp only [EthLib.Cryptography.Hash.Keccak.round, EthLib.Cryptography.Hash.Keccak.iota, ← h]
  rfl

/-- The round constants of the Rust code are EthLib's: compared by the kernel. -/
theorem RC_eq : ∀ i : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS,
    lane (keccak40.RC.val[i.val]'(by simp; exact i.isLt)) =
      EthLib.Cryptography.Hash.Keccak.RC[i] := by
  decide +kernel

/-- Rounds `i` to 23 of the Rust loop are EthLib's rounds `i` to 23. -/
theorem keccak_f1600_loop_spec (k : Nat) : ∀ (i : Std.Usize) (a : keccak40.State),
    i.val + k = 24 →
    keccak40.keccak_f1600_loop a i ⦃ r =>
      r = ofE (EthLib.Cryptography.Hash.Keccak.rounds i.val k (toE a)) ⦄ := by
  induction k with
  | zero =>
    intro i a h
    unfold keccak40.keccak_f1600_loop
    have : ¬ i < 24#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, EthLib.Cryptography.Hash.Keccak.rounds_zero,
      ofE_toE]
  | succ k ih =>
    intro i a h
    unfold keccak40.keccak_f1600_loop
    have hi : i < 24#usize := by scalar_tac
    simp only [hi, ↓reduceIte]
    step with Array.index_usize_spec as ⟨ rc, hrc ⟩
    have hlt : i.val < EthLib.Cryptography.Hash.Keccak.ROUNDS := by
      simp [EthLib.Cryptography.Hash.Keccak.ROUNDS]; omega
    rw [round_eq rc a ⟨i.val, hlt⟩ (by rw [hrc]; exact RC_eq ⟨i.val, hlt⟩), bind_ok]
    step as ⟨ i2, hi2 ⟩
    apply WP.spec_mono (ih i2 _ (by omega))
    intro r hr
    rw [hr, EthLib.Cryptography.Hash.Keccak.rounds_succ hlt, toE_ofE, hi2]

/-- **The Rust `keccak_f1600` is EthLib's Keccak-f[1600]**, and never fails. -/
theorem keccak_f1600_eq (a : keccak40.State) :
    keccak40.keccak_f1600 a = ok (ofE (EthLib.Cryptography.Hash.Keccak.keccakF (toE a))) := by
  have h := keccak_f1600_loop_spec 24 0#usize a (by simp)
  rw [EthLib.Cryptography.Hash.Keccak.keccakF_eq_rounds]
  unfold keccak40.keccak_f1600
  revert h
  generalize keccak40.keccak_f1600_loop a 0#usize = m
  intro h
  cases m with
  | ret r => rw [WP.spec_ok] at h; rw [h]; rfl
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

end Libssz.Eip8526.Keccak
