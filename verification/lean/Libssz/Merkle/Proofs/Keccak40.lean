module

public import Libssz.Merkle.Code.Funs
public import Libssz.Proofs.Bridge
public import EthLib.Cryptography.Proofs.Hash.Keccak320

@[expose] public section

/-!
# Stage 2 Proof: Scalar `Keccak-f[1600]` 80B → 40B Compressor

Proves that the Charon+Aeneas extraction of `crates/ssz-merkle/src/keccak40.rs`:
- `keccak40.theta`, `rho`, `pi`, `chi`, `iota`, `round`, `keccak_f1600`
- `keccak40.compress_80_to_40`
- `keccak40.shake256_pair_40` (FIPS 202 `SHAKE256-320`, `suffix = 0x1f`)
- `keccak40.keccak_pair_40` (legacy `Keccak-320`, `suffix = 0x01`)

is bit-for-bit equal to `EthLib.Cryptography.Hash.Keccak.keccakSponge320Bytes`
(and therefore to `shake256_320Bytes` and `keccak320Bytes`), with zero external
cryptographic axioms.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open EthLib.Cryptography.Hash.Keccak

namespace Libssz.Merkle.Keccak40

/-- View an Aeneas `Std.U64` as Lean's `UInt64`. -/
@[inline] def u64 (x : Std.U64) : UInt64 := UInt64.ofBitVec x.bv

/-- View an Aeneas `Array Std.U8 40#usize` as an EthLib `Vector UInt8 40`. -/
def vec40 (a : Std.Array Std.U8 40#usize) : Vector UInt8 40 :=
  ⟨(a.val.map byte).toArray, by simp [a.property]⟩

/-- Map the extracted 25-lane state to EthLib's `Keccak.State`. -/
def toEthState (s : keccak40.State) : EthLib.Cryptography.Hash.Keccak.State :=
  ⟨u64 s.a0, u64 s.a1, u64 s.a2, u64 s.a3, u64 s.a4,
   u64 s.a5, u64 s.a6, u64 s.a7, u64 s.a8, u64 s.a9,
   u64 s.a10, u64 s.a11, u64 s.a12, u64 s.a13, u64 s.a14,
   u64 s.a15, u64 s.a16, u64 s.a17, u64 s.a18, u64 s.a19,
   u64 s.a20, u64 s.a21, u64 s.a22, u64 s.a23, u64 s.a24⟩

private theorem u64_xor (x y : Std.U64) : u64 (x ^^^ y) = u64 x ^^^ u64 y := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64_and (x y : Std.U64) : u64 (x &&& y) = u64 x &&& u64 y := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64_or (x y : Std.U64) : u64 (x ||| y) = u64 x ||| u64 y := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64_not (x : Std.U64) : u64 (~~~ x) = ~~~ u64 x := by
  apply UInt64.eq_of_toBitVec_eq; rfl

private theorem u64_cast_u8 (b : Std.U8) :
    u64 (UScalar.cast .U64 b) = (byte b).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [u64, byte, UInt64.toBitVec_ofBitVec, UInt8.toUInt64, UScalar.cast]
  rfl

private theorem byte_cast_u64 (x : Std.U64) :
    byte (UScalar.cast .U8 x) = (u64 x).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [u64, byte, UInt8.toBitVec_ofBitVec, UInt64.toUInt8, UScalar.cast]
  rfl

private theorem bv_mod64_toNat (m : Nat) (hm : m < 64) :
    ((UInt64.ofNat m).toBitVec % (64 : BitVec 64)).toNat = m := by
  change (BitVec.ofNat 64 m % BitVec.ofNat 64 64).toNat = m
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : m % 2 ^ 64 = m := Nat.mod_eq_of_lt (by omega)
  have h2 : 64 % 2 ^ 64 = 64 := by decide
  rw [h1, h2]
  exact Nat.mod_eq_of_lt hm

private theorem u64_shl_u32 (v : Std.U64) (n : Std.U32) (hn : n.val < 64) :
    (v <<< n) ⦃ r => u64 r = u64 v <<< UInt64.ofNat n.val ⦄ := by
  step as ⟨r, _, hbv⟩
  apply UInt64.eq_of_toBitVec_eq
  have hbv' : (u64 r).toBitVec = (u64 v).toBitVec <<< n.val := hbv
  rw [hbv', UInt64.toBitVec_shiftLeft]
  change (u64 v).toBitVec <<< n.val =
    (u64 v).toBitVec <<< ((UInt64.ofNat n.val).toBitVec % (64 : BitVec 64)).toNat
  rw [bv_mod64_toNat n.val hn]

private theorem u64_shr_u32 (v : Std.U64) (n : Std.U32) (hn : n.val < 64) :
    (v >>> n) ⦃ r => u64 r = u64 v >>> UInt64.ofNat n.val ⦄ := by
  step as ⟨r, _, hbv⟩
  apply UInt64.eq_of_toBitVec_eq
  have hbv' : (u64 r).toBitVec = (u64 v).toBitVec >>> n.val := hbv
  rw [hbv', UInt64.toBitVec_shiftRight]
  change (u64 v).toBitVec >>> n.val =
    (u64 v).toBitVec >>> ((UInt64.ofNat n.val).toBitVec % (64 : BitVec 64)).toNat
  rw [bv_mod64_toNat n.val hn]

private theorem u64_shl_i32 (v : Std.U64) (n : Std.I32) (h0 : 0 ≤ n.val) (hn : n.val < 64) :
    (v <<< n) ⦃ r => u64 r = u64 v <<< UInt64.ofNat n.val.toNat ⦄ := by
  step as ⟨r, _, hbv⟩
  apply UInt64.eq_of_toBitVec_eq
  have hbv' : (u64 r).toBitVec = (u64 v).toBitVec <<< n.val.toNat := hbv
  rw [hbv', UInt64.toBitVec_shiftLeft]
  change (u64 v).toBitVec <<< n.val.toNat =
    (u64 v).toBitVec <<< ((UInt64.ofNat n.val.toNat).toBitVec % (64 : BitVec 64)).toNat
  rw [bv_mod64_toNat n.val.toNat (by omega)]

theorem rotl.spec (v : Std.U64) (n : Std.U32) (h1 : 1 ≤ n.val) (h2 : n.val < 64) :
    keccak40.rotl v n ⦃ r => u64 r = EthLib.Cryptography.Hash.Keccak.rotl (u64 v) (UInt64.ofNat n.val) ⦄ := by
  unfold keccak40.rotl
  step with u64_shl_u32 v n h2 as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1_lt : i1.val < 64 := by scalar_tac
  step with u64_shr_u32 v i1 hi1_lt as ⟨i2, hi2⟩
  rw [u64_or, hi, hi2]
  unfold EthLib.Cryptography.Hash.Keccak.rotl
  have hi1_eq : i1.val = 64 - n.val := by scalar_tac
  rw [hi1_eq]
  have hsub : UInt64.ofNat (64 - n.val) = (64 : UInt64) - UInt64.ofNat n.val := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toBitVec_sub, BitVec.toNat_sub]
    change (BitVec.ofNat 64 (64 - n.val)).toNat =
      (2 ^ 64 - (BitVec.ofNat 64 n.val).toNat + (BitVec.ofNat 64 64).toNat) % 2 ^ 64
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have ha : (64 - n.val) % 2 ^ 64 = 64 - n.val := Nat.mod_eq_of_lt (by omega)
    have hb : n.val % 2 ^ 64 = n.val := Nat.mod_eq_of_lt (by omega)
    have hc : 64 % 2 ^ 64 = 64 := by decide
    rw [ha, hb, hc]
    have hpow : 64 < 2 ^ 64 := by decide
    have hsum : 2 ^ 64 - n.val + 64 = 2 ^ 64 + (64 - n.val) := by omega
    rw [hsum, Nat.add_mod_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hsub]

private theorem rotl_zero (v : UInt64) :
    EthLib.Cryptography.Hash.Keccak.rotl v 0 = v := by
  unfold EthLib.Cryptography.Hash.Keccak.rotl
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  change v.toBitVec <<< (0 : BitVec 64) ||| v.toBitVec >>> (0 : BitVec 64) = v.toBitVec
  simp

theorem theta.spec (a : keccak40.State) :
    keccak40.theta a ⦃ r => toEthState r = EthLib.Cryptography.Hash.Keccak.theta (toEthState a) ⦄ := by
  unfold keccak40.theta
  simp only [lift, bind_ok]
  step with rotl.spec _ 1#u32 (by decide) (by decide) as ⟨r0, hr0⟩
  step with rotl.spec _ 1#u32 (by decide) (by decide) as ⟨r1, hr1⟩
  step with rotl.spec _ 1#u32 (by decide) (by decide) as ⟨r2, hr2⟩
  step with rotl.spec _ 1#u32 (by decide) (by decide) as ⟨r3, hr3⟩
  step with rotl.spec _ 1#u32 (by decide) (by decide) as ⟨r4, hr4⟩
  simp only [toEthState, EthLib.Cryptography.Hash.Keccak.theta, u64_xor, hr0, hr1, hr2, hr3, hr4]
  rfl

theorem rho.spec (a : keccak40.State) :
    keccak40.rho a ⦃ r => toEthState r = EthLib.Cryptography.Hash.Keccak.rho (toEthState a) ⦄ := by
  unfold keccak40.rho
  step with rotl.spec a.a1 1#u32 (by decide) (by decide) as ⟨r1, hr1⟩
  step with rotl.spec a.a2 62#u32 (by decide) (by decide) as ⟨r2, hr2⟩
  step with rotl.spec a.a3 28#u32 (by decide) (by decide) as ⟨r3, hr3⟩
  step with rotl.spec a.a4 27#u32 (by decide) (by decide) as ⟨r4, hr4⟩
  step with rotl.spec a.a5 36#u32 (by decide) (by decide) as ⟨r5, hr5⟩
  step with rotl.spec a.a6 44#u32 (by decide) (by decide) as ⟨r6, hr6⟩
  step with rotl.spec a.a7 6#u32 (by decide) (by decide) as ⟨r7, hr7⟩
  step with rotl.spec a.a8 55#u32 (by decide) (by decide) as ⟨r8, hr8⟩
  step with rotl.spec a.a9 20#u32 (by decide) (by decide) as ⟨r9, hr9⟩
  step with rotl.spec a.a10 3#u32 (by decide) (by decide) as ⟨r10, hr10⟩
  step with rotl.spec a.a11 10#u32 (by decide) (by decide) as ⟨r11, hr11⟩
  step with rotl.spec a.a12 43#u32 (by decide) (by decide) as ⟨r12, hr12⟩
  step with rotl.spec a.a13 25#u32 (by decide) (by decide) as ⟨r13, hr13⟩
  step with rotl.spec a.a14 39#u32 (by decide) (by decide) as ⟨r14, hr14⟩
  step with rotl.spec a.a15 41#u32 (by decide) (by decide) as ⟨r15, hr15⟩
  step with rotl.spec a.a16 45#u32 (by decide) (by decide) as ⟨r16, hr16⟩
  step with rotl.spec a.a17 15#u32 (by decide) (by decide) as ⟨r17, hr17⟩
  step with rotl.spec a.a18 21#u32 (by decide) (by decide) as ⟨r18, hr18⟩
  step with rotl.spec a.a19 8#u32 (by decide) (by decide) as ⟨r19, hr19⟩
  step with rotl.spec a.a20 18#u32 (by decide) (by decide) as ⟨r20, hr20⟩
  step with rotl.spec a.a21 2#u32 (by decide) (by decide) as ⟨r21, hr21⟩
  step with rotl.spec a.a22 61#u32 (by decide) (by decide) as ⟨r22, hr22⟩
  step with rotl.spec a.a23 56#u32 (by decide) (by decide) as ⟨r23, hr23⟩
  step with rotl.spec a.a24 14#u32 (by decide) (by decide) as ⟨r24, hr24⟩
  simp only [toEthState, EthLib.Cryptography.Hash.Keccak.rho, rotl_zero,
    hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14,
    hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24]
  rfl

theorem pi.spec (a : keccak40.State) :
    keccak40.pi a ⦃ r => toEthState r = EthLib.Cryptography.Hash.Keccak.pi (toEthState a) ⦄ := by
  unfold keccak40.pi
  simp only [WP.spec_ok, toEthState, EthLib.Cryptography.Hash.Keccak.pi]

theorem chi.spec (a : keccak40.State) :
    keccak40.chi a ⦃ r => toEthState r = EthLib.Cryptography.Hash.Keccak.chi (toEthState a) ⦄ := by
  unfold keccak40.chi
  simp only [lift, bind_ok, WP.spec_ok, toEthState, EthLib.Cryptography.Hash.Keccak.chi,
    u64_xor, u64_and, u64_not]

theorem iota.spec (ir : Fin ROUNDS) (rc : Std.U64) (hrc : u64 rc = RC[ir]) (a : keccak40.State) :
    keccak40.iota rc a ⦃ r => toEthState r = EthLib.Cryptography.Hash.Keccak.iota ir (toEthState a) ⦄ := by
  unfold keccak40.iota
  simp only [lift, bind_ok, WP.spec_ok, toEthState, EthLib.Cryptography.Hash.Keccak.iota,
    u64_xor, hrc]

theorem round.spec (ir : Fin ROUNDS) (rc : Std.U64) (hrc : u64 rc = RC[ir]) (a : keccak40.State) :
    keccak40.round rc a ⦃ r => toEthState r = EthLib.Cryptography.Hash.Keccak.round ir (toEthState a) ⦄ := by
  unfold keccak40.round
  step with theta.spec a as ⟨s, hs⟩
  step with rho.spec s as ⟨s1, hs1⟩
  step with pi.spec s1 as ⟨s2, hs2⟩
  step with chi.spec s2 as ⟨s3, hs3⟩
  step with iota.spec ir rc hrc s3 as ⟨s4, hs4⟩
  rw [hs4, hs3, hs2, hs1, hs]
  rfl

private theorem rc_table_eq :
    ∀ (k : Fin ROUNDS),
      u64 (keccak40.RC.val[k.val]'(by simp [keccak40.RC.property]; exact k.isLt)) = RC[k] := by
  intro ⟨k, hk⟩
  have hk24 : k < 24 := hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
      k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold keccak40.RC; rfl)

private theorem rc_eq (i : Std.Usize) (hi : i.val < ROUNDS) :
    Array.index_usize keccak40.RC i ⦃ rc => u64 rc = RC[(⟨i.val, hi⟩ : Fin ROUNDS)] ⦄ := by
  have hi24 : i.val < 24 := hi
  step as ⟨rc, hrc⟩
  simpa [hrc] using rc_table_eq ⟨i.val, hi⟩

theorem keccak_f1600_loop.spec (i : Std.Usize) (hi : i.val ≤ 24) (a : keccak40.State) :
    keccak40.keccak_f1600_loop a i ⦃ r =>
      toEthState r = keccakF.roundsFrom i.val (toEthState a) ⦄ := by
  unfold keccak40.keccak_f1600_loop
  split
  · rename_i hlt
    have hlt' : i.val < ROUNDS := by unfold ROUNDS; scalar_tac
    step with rc_eq i hlt' as ⟨rc, hrc⟩
    step with round.spec ⟨i.val, hlt'⟩ rc hrc a as ⟨a1, ha1⟩
    step as ⟨i2, hi2⟩
    have hi2_le : i2.val ≤ 24 := by scalar_tac
    step with keccak_f1600_loop.spec i2 hi2_le a1 as ⟨r, hr⟩
    rw [hr, ha1]
    have hi2_eq : i2.val = i.val + 1 := by scalar_tac
    rw [hi2_eq]
    conv_rhs => unfold keccakF.roundsFrom
    simp only [hlt', ↓reduceDIte]
  · rename_i hge
    have hge' : ¬ (i.val < ROUNDS) := by unfold ROUNDS; scalar_tac
    simp only [WP.spec_ok]
    conv_rhs => unfold keccakF.roundsFrom
    simp only [hge', ↓reduceDIte]
termination_by 24 - i.val
decreasing_by scalar_tac

theorem keccak_f1600.spec (a : keccak40.State) :
    keccak40.keccak_f1600 a ⦃ r => toEthState r = keccakF (toEthState a) ⦄ := by
  simpa [keccak40.keccak_f1600, keccakF] using keccak_f1600_loop.spec 0#usize (by decide) a

private theorem vec40_get (src : Std.Array Std.U8 40#usize) (k : Nat) (hk : k < 40) :
    (vec40 src)[k]'hk = byte (src.val[k]'(by rw [src.property]; exact hk)) := by
  exact List.getElem_map byte

private theorem load_lane_40.spec (src : Std.Array Std.U8 40#usize) (idx : Fin 5)
    (off : Std.Usize) (hoff : off.val = 8 * idx.val) :
    keccak40.load_lane_40 src off ⦃ r => u64 r = vecLane40 (vec40 src) idx ⦄ := by
  unfold keccak40.load_lane_40
  simp only [lift, bind_ok]
  step as ⟨b0, hb0⟩
  step as ⟨o1, ho1⟩
  step as ⟨b1, hb1⟩
  step with u64_shl_i32 _ 8#i32 (by decide) (by decide) as ⟨s1, hs1⟩
  step as ⟨o2, ho2⟩
  step as ⟨b2, hb2⟩
  step with u64_shl_i32 _ 16#i32 (by decide) (by decide) as ⟨s2, hs2⟩
  step as ⟨o3, ho3⟩
  step as ⟨b3, hb3⟩
  step with u64_shl_i32 _ 24#i32 (by decide) (by decide) as ⟨s3, hs3⟩
  step as ⟨o4, ho4⟩
  step as ⟨b4, hb4⟩
  step with u64_shl_i32 _ 32#i32 (by decide) (by decide) as ⟨s4, hs4⟩
  step as ⟨o5, ho5⟩
  step as ⟨b5, hb5⟩
  step with u64_shl_i32 _ 40#i32 (by decide) (by decide) as ⟨s5, hs5⟩
  step as ⟨o6, ho6⟩
  step as ⟨b6, hb6⟩
  step with u64_shl_i32 _ 48#i32 (by decide) (by decide) as ⟨s6, hs6⟩
  step as ⟨o7, ho7⟩
  step as ⟨b7, hb7⟩
  step with u64_shl_i32 _ 56#i32 (by decide) (by decide) as ⟨s7, hs7⟩
  simp only [u64_or, hs1, hs2, hs3, hs4, hs5, hs6, hs7, u64_cast_u8, vecLane40]
  have e0 : off.val = 8 * idx.val := hoff
  have e1 : o1.val = 8 * idx.val + 1 := by scalar_tac
  have e2 : o2.val = 8 * idx.val + 2 := by scalar_tac
  have e3 : o3.val = 8 * idx.val + 3 := by scalar_tac
  have e4 : o4.val = 8 * idx.val + 4 := by scalar_tac
  have e5 : o5.val = 8 * idx.val + 5 := by scalar_tac
  have e6 : o6.val = 8 * idx.val + 6 := by scalar_tac
  have e7 : o7.val = 8 * idx.val + 7 := by scalar_tac
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, vec40_get]
  simp only [e0, e1, e2, e3, e4, e5, e6, e7]
  rfl

private theorem lane_byte.spec (v : Std.U64) (sh : Std.U32) (hsh : sh.val < 64) :
    keccak40.lane_byte v sh ⦃ r => byte r = (u64 v >>> UInt64.ofNat sh.val).toUInt8 ⦄ := by
  unfold keccak40.lane_byte
  step with u64_shr_u32 v sh hsh as ⟨w, hw⟩
  rw [byte_cast_u64, hw]

theorem squeeze_40.spec (s : keccak40.State) :
    keccak40.squeeze_40 s ⦃ r => bytes r.val = (squeeze320 (toEthState s)).toArray ⦄ := by
  unfold keccak40.squeeze_40
  step with lane_byte.spec s.a0 0#u32 (by decide) as ⟨b0, hb0⟩
  step with lane_byte.spec s.a0 8#u32 (by decide) as ⟨b1, hb1⟩
  step with lane_byte.spec s.a0 16#u32 (by decide) as ⟨b2, hb2⟩
  step with lane_byte.spec s.a0 24#u32 (by decide) as ⟨b3, hb3⟩
  step with lane_byte.spec s.a0 32#u32 (by decide) as ⟨b4, hb4⟩
  step with lane_byte.spec s.a0 40#u32 (by decide) as ⟨b5, hb5⟩
  step with lane_byte.spec s.a0 48#u32 (by decide) as ⟨b6, hb6⟩
  step with lane_byte.spec s.a0 56#u32 (by decide) as ⟨b7, hb7⟩
  step with lane_byte.spec s.a1 0#u32 (by decide) as ⟨b8, hb8⟩
  step with lane_byte.spec s.a1 8#u32 (by decide) as ⟨b9, hb9⟩
  step with lane_byte.spec s.a1 16#u32 (by decide) as ⟨b10, hb10⟩
  step with lane_byte.spec s.a1 24#u32 (by decide) as ⟨b11, hb11⟩
  step with lane_byte.spec s.a1 32#u32 (by decide) as ⟨b12, hb12⟩
  step with lane_byte.spec s.a1 40#u32 (by decide) as ⟨b13, hb13⟩
  step with lane_byte.spec s.a1 48#u32 (by decide) as ⟨b14, hb14⟩
  step with lane_byte.spec s.a1 56#u32 (by decide) as ⟨b15, hb15⟩
  step with lane_byte.spec s.a2 0#u32 (by decide) as ⟨b16, hb16⟩
  step with lane_byte.spec s.a2 8#u32 (by decide) as ⟨b17, hb17⟩
  step with lane_byte.spec s.a2 16#u32 (by decide) as ⟨b18, hb18⟩
  step with lane_byte.spec s.a2 24#u32 (by decide) as ⟨b19, hb19⟩
  step with lane_byte.spec s.a2 32#u32 (by decide) as ⟨b20, hb20⟩
  step with lane_byte.spec s.a2 40#u32 (by decide) as ⟨b21, hb21⟩
  step with lane_byte.spec s.a2 48#u32 (by decide) as ⟨b22, hb22⟩
  step with lane_byte.spec s.a2 56#u32 (by decide) as ⟨b23, hb23⟩
  step with lane_byte.spec s.a3 0#u32 (by decide) as ⟨b24, hb24⟩
  step with lane_byte.spec s.a3 8#u32 (by decide) as ⟨b25, hb25⟩
  step with lane_byte.spec s.a3 16#u32 (by decide) as ⟨b26, hb26⟩
  step with lane_byte.spec s.a3 24#u32 (by decide) as ⟨b27, hb27⟩
  step with lane_byte.spec s.a3 32#u32 (by decide) as ⟨b28, hb28⟩
  step with lane_byte.spec s.a3 40#u32 (by decide) as ⟨b29, hb29⟩
  step with lane_byte.spec s.a3 48#u32 (by decide) as ⟨b30, hb30⟩
  step with lane_byte.spec s.a3 56#u32 (by decide) as ⟨b31, hb31⟩
  step with lane_byte.spec s.a4 0#u32 (by decide) as ⟨b32, hb32⟩
  step with lane_byte.spec s.a4 8#u32 (by decide) as ⟨b33, hb33⟩
  step with lane_byte.spec s.a4 16#u32 (by decide) as ⟨b34, hb34⟩
  step with lane_byte.spec s.a4 24#u32 (by decide) as ⟨b35, hb35⟩
  step with lane_byte.spec s.a4 32#u32 (by decide) as ⟨b36, hb36⟩
  step with lane_byte.spec s.a4 40#u32 (by decide) as ⟨b37, hb37⟩
  step with lane_byte.spec s.a4 48#u32 (by decide) as ⟨b38, hb38⟩
  step with lane_byte.spec s.a4 56#u32 (by decide) as ⟨b39, hb39⟩
  change (List.map byte [
      b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
      b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30,
      b31, b32, b33, b34, b35, b36, b37, b38, b39]).toArray =
    (squeeze320 (toEthState s)).toArray
  simp only [List.map_cons, List.map_nil, squeeze320, toEthState,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9,
    hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19,
    hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29,
    hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38, hb39]
  rfl

/-- **Main Stage 2 compression theorem**: the extracted Rust `compress_80_to_40` computes
EthLib's general 320-bit Keccak/SHAKE sponge `keccakSponge320Bytes` on `left ++ right`. -/
theorem compress_80_to_40.spec (left right : Std.Array Std.U8 40#usize) (suffix : Std.U8) :
    keccak40.compress_80_to_40 left right suffix ⦃ r =>
      bytes r.val =
        (keccakSponge320Bytes (byte suffix) (⟨bytes left.val⟩ ++ ⟨bytes right.val⟩)).data ⦄ := by
  unfold keccak40.compress_80_to_40
  step with load_lane_40.spec left ⟨0, by decide⟩ 0#usize rfl as ⟨l0, hl0⟩
  step with load_lane_40.spec left ⟨1, by decide⟩ 8#usize rfl as ⟨l1, hl1⟩
  step with load_lane_40.spec left ⟨2, by decide⟩ 16#usize rfl as ⟨l2, hl2⟩
  step with load_lane_40.spec left ⟨3, by decide⟩ 24#usize rfl as ⟨l3, hl3⟩
  step with load_lane_40.spec left ⟨4, by decide⟩ 32#usize rfl as ⟨l4, hl4⟩
  step with load_lane_40.spec right ⟨0, by decide⟩ 0#usize rfl as ⟨r0, hr0⟩
  step with load_lane_40.spec right ⟨1, by decide⟩ 8#usize rfl as ⟨r1, hr1⟩
  step with load_lane_40.spec right ⟨2, by decide⟩ 16#usize rfl as ⟨r2, hr2⟩
  step with load_lane_40.spec right ⟨3, by decide⟩ 24#usize rfl as ⟨r3, hr3⟩
  step with load_lane_40.spec right ⟨4, by decide⟩ 32#usize rfl as ⟨r4, hr4⟩
  simp only [lift, bind_ok]
  step with keccak_f1600.spec _ as ⟨s, hs⟩
  step with squeeze_40.spec s as ⟨out, hout⟩
  rw [hout, hs]
  have hst : toEthState
      { a0 := l0, a1 := l1, a2 := l2, a3 := l3, a4 := l4,
        a5 := r0, a6 := r1, a7 := r2, a8 := r3, a9 := r4,
        a10 := UScalar.cast .U64 suffix,
        a11 := 0#u64, a12 := 0#u64, a13 := 0#u64, a14 := 0#u64, a15 := 0#u64,
        a16 := 9223372036854775808#u64,
        a17 := 0#u64, a18 := 0#u64, a19 := 0#u64, a20 := 0#u64,
        a21 := 0#u64, a22 := 0#u64, a23 := 0#u64, a24 := 0#u64 } =
      compress80State (byte suffix) (vec40 left) (vec40 right) := by
    simp only [toEthState, compress80State, hl0, hl1, hl2, hl3, hl4, hr0, hr1, hr2, hr3, hr4,
      u64_cast_u8]
    rfl
  rw [hst]
  change (compress80 (byte suffix) (vec40 left) (vec40 right)).toArray =
    (keccakSponge320Bytes (byte suffix) (⟨bytes left.val⟩ ++ ⟨bytes right.val⟩)).data
  rw [compress80_eq_sponge]
  rfl

/-- **Stage 2 FIPS 202 `SHAKE256-320` theorem**: `shake256_pair_40` computes EthLib's
`shake256_320Bytes (left ++ right)`. -/
theorem shake256_pair_40.spec (left right : Std.Array Std.U8 40#usize) :
    keccak40.shake256_pair_40 left right ⦃ r =>
      bytes r.val =
        (shake256_320Bytes (⟨bytes left.val⟩ ++ ⟨bytes right.val⟩)).data ⦄ := by
  unfold keccak40.shake256_pair_40
  simpa [keccak40.SHAKE256_SUFFIX, shake256_320Bytes, SHAKE256_SUFFIX, byte] using
    compress_80_to_40.spec left right keccak40.SHAKE256_SUFFIX

/-- **Stage 2 legacy `Keccak-320` theorem**: `keccak_pair_40` computes EthLib's
`keccak320Bytes (left ++ right)`. -/
theorem keccak_pair_40.spec (left right : Std.Array Std.U8 40#usize) :
    keccak40.keccak_pair_40 left right ⦃ r =>
      bytes r.val =
        (keccak320Bytes (⟨bytes left.val⟩ ++ ⟨bytes right.val⟩)).data ⦄ := by
  unfold keccak40.keccak_pair_40
  simpa [keccak40.KECCAK_LEGACY_SUFFIX, keccak320Bytes, KECCAK_LEGACY_SUFFIX, byte] using
    compress_80_to_40.spec left right keccak40.KECCAK_LEGACY_SUFFIX

end Libssz.Merkle.Keccak40
