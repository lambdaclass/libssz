module
public import Libssz.Merkle.Code.Funs
public import Libssz.Proofs.Bytes
public import EthLib.Cryptography.Proofs.Hash.Keccak320
public import EthLib.Serialization.Ssz.Merkle.Scheme40
@[expose] public section

/-!
# The 40-byte `ZERO_HASHES_SHAKE256_40` and `ZERO_HASHES_KECCAK_40` tables

Proves via `decide +kernel` that all 65 rows of both build-time tables equal `zeroRoot40` under
`EthLib`'s FIPS 202 `shake256_320Bytes` and legacy `keccak320Bytes` specifications.
Neither `build.rs` nor any external hash crate is trusted.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Serialization.Ssz

namespace Libssz.Merkle

/-- Row `k` of `ZERO_HASHES_SHAKE256_40` as EthLib `Bytes`. -/
def shake256ZeroRow (k : Nat) : Bytes :=
  bytes (merkle40.ZERO_HASHES_SHAKE256_40.val[k]!).val

/-- Row `k` of `ZERO_HASHES_KECCAK_40` as EthLib `Bytes`. -/
def keccakZeroRow (k : Nat) : Bytes :=
  bytes (merkle40.ZERO_HASHES_KECCAK_40.val[k]!).val

private def toVec40 (b : Bytes) : Vector UInt8 40 :=
  Vector.ofFn fun i => b[i.val]?.getD 0

private theorem toVec40_toArray (b : Bytes) (hb : b.size = 40) :
    (toVec40 b).toArray = b := by
  apply Array.ext
  · simp [toVec40, hb]
  · intro i h1 h2
    simp only [toVec40, Vector.toArray_ofFn, Array.getElem_ofFn]
    rw [Array.getElem?_eq_getElem h2, Option.getD_some]

private theorem combine40_eq_compress80 (suffix : UInt8) (a b : Bytes)
    (ha : a.size = 40) (hb : b.size = 40) :
    combine40 (keccakSponge320Bytes suffix) a b =
      (compress80 suffix (toVec40 a) (toVec40 b)).toArray := by
  have hsp := compress80_eq_sponge suffix (toVec40 a) (toVec40 b)
  have happ : ByteArray.mk (a ++ b) =
      ByteArray.mk (toVec40 a).toArray ++ ByteArray.mk (toVec40 b).toArray := by
    rw [toVec40_toArray a ha, toVec40_toArray b hb]
    apply ByteArray.ext; simp [ByteArray.data_append]
  unfold combine40 keccakSponge320Bytes
  rw [happ, ← hsp]

private theorem shake256ZeroRow_size (k : Nat) (hk : k ≤ 64) :
    (shake256ZeroRow k).size = 40 := by
  have h1 : k < 65 := by omega
  have h2 : k < merkle40.ZERO_HASHES_SHAKE256_40.val.length := by
    simpa [merkle40.ZERO_HASHES_SHAKE256_40.property] using h1
  unfold shake256ZeroRow
  rw [Libssz.Proofs.bytes_size]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  exact (merkle40.ZERO_HASHES_SHAKE256_40.val[k]).property

private theorem keccakZeroRow_size (k : Nat) (hk : k ≤ 64) :
    (keccakZeroRow k).size = 40 := by
  have h1 : k < 65 := by omega
  have h2 : k < merkle40.ZERO_HASHES_KECCAK_40.val.length := by
    simpa [merkle40.ZERO_HASHES_KECCAK_40.property] using h1
  unfold keccakZeroRow
  rw [Libssz.Proofs.bytes_size]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  exact (merkle40.ZERO_HASHES_KECCAK_40.val[k]).property

theorem shake256ZeroRow_zero : shake256ZeroRow 0 = zeroNode40 := by decide +kernel
theorem keccakZeroRow_zero : keccakZeroRow 0 = zeroNode40 := by decide +kernel

private theorem shake256ZeroRow_step_0 : ∀ r < 4,
    shake256ZeroRow (0 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (0 + r)))
      (toVec40 (shake256ZeroRow (0 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_1 : ∀ r < 4,
    shake256ZeroRow (4 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (4 + r)))
      (toVec40 (shake256ZeroRow (4 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_2 : ∀ r < 4,
    shake256ZeroRow (8 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (8 + r)))
      (toVec40 (shake256ZeroRow (8 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_3 : ∀ r < 4,
    shake256ZeroRow (12 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (12 + r)))
      (toVec40 (shake256ZeroRow (12 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_4 : ∀ r < 4,
    shake256ZeroRow (16 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (16 + r)))
      (toVec40 (shake256ZeroRow (16 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_5 : ∀ r < 4,
    shake256ZeroRow (20 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (20 + r)))
      (toVec40 (shake256ZeroRow (20 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_6 : ∀ r < 4,
    shake256ZeroRow (24 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (24 + r)))
      (toVec40 (shake256ZeroRow (24 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_7 : ∀ r < 4,
    shake256ZeroRow (28 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (28 + r)))
      (toVec40 (shake256ZeroRow (28 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_8 : ∀ r < 4,
    shake256ZeroRow (32 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (32 + r)))
      (toVec40 (shake256ZeroRow (32 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_9 : ∀ r < 4,
    shake256ZeroRow (36 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (36 + r)))
      (toVec40 (shake256ZeroRow (36 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_10 : ∀ r < 4,
    shake256ZeroRow (40 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (40 + r)))
      (toVec40 (shake256ZeroRow (40 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_11 : ∀ r < 4,
    shake256ZeroRow (44 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (44 + r)))
      (toVec40 (shake256ZeroRow (44 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_12 : ∀ r < 4,
    shake256ZeroRow (48 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (48 + r)))
      (toVec40 (shake256ZeroRow (48 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_13 : ∀ r < 4,
    shake256ZeroRow (52 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (52 + r)))
      (toVec40 (shake256ZeroRow (52 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_14 : ∀ r < 4,
    shake256ZeroRow (56 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (56 + r)))
      (toVec40 (shake256ZeroRow (56 + r)))).toArray := by
  decide +kernel

private theorem shake256ZeroRow_step_15 : ∀ r < 4,
    shake256ZeroRow (60 + r + 1) =
    (compress80 SHAKE256_SUFFIX (toVec40 (shake256ZeroRow (60 + r)))
      (toVec40 (shake256ZeroRow (60 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_0 : ∀ r < 4,
    keccakZeroRow (0 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (0 + r)))
      (toVec40 (keccakZeroRow (0 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_1 : ∀ r < 4,
    keccakZeroRow (4 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (4 + r)))
      (toVec40 (keccakZeroRow (4 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_2 : ∀ r < 4,
    keccakZeroRow (8 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (8 + r)))
      (toVec40 (keccakZeroRow (8 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_3 : ∀ r < 4,
    keccakZeroRow (12 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (12 + r)))
      (toVec40 (keccakZeroRow (12 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_4 : ∀ r < 4,
    keccakZeroRow (16 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (16 + r)))
      (toVec40 (keccakZeroRow (16 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_5 : ∀ r < 4,
    keccakZeroRow (20 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (20 + r)))
      (toVec40 (keccakZeroRow (20 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_6 : ∀ r < 4,
    keccakZeroRow (24 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (24 + r)))
      (toVec40 (keccakZeroRow (24 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_7 : ∀ r < 4,
    keccakZeroRow (28 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (28 + r)))
      (toVec40 (keccakZeroRow (28 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_8 : ∀ r < 4,
    keccakZeroRow (32 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (32 + r)))
      (toVec40 (keccakZeroRow (32 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_9 : ∀ r < 4,
    keccakZeroRow (36 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (36 + r)))
      (toVec40 (keccakZeroRow (36 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_10 : ∀ r < 4,
    keccakZeroRow (40 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (40 + r)))
      (toVec40 (keccakZeroRow (40 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_11 : ∀ r < 4,
    keccakZeroRow (44 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (44 + r)))
      (toVec40 (keccakZeroRow (44 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_12 : ∀ r < 4,
    keccakZeroRow (48 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (48 + r)))
      (toVec40 (keccakZeroRow (48 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_13 : ∀ r < 4,
    keccakZeroRow (52 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (52 + r)))
      (toVec40 (keccakZeroRow (52 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_14 : ∀ r < 4,
    keccakZeroRow (56 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (56 + r)))
      (toVec40 (keccakZeroRow (56 + r)))).toArray := by
  decide +kernel

private theorem keccakZeroRow_step_15 : ∀ r < 4,
    keccakZeroRow (60 + r + 1) =
    (compress80 KECCAK_LEGACY_SUFFIX (toVec40 (keccakZeroRow (60 + r)))
      (toVec40 (keccakZeroRow (60 + r)))).toArray := by
  decide +kernel


theorem shake256ZeroRow_succ (k : Nat) (h : k < 64) :
    shake256ZeroRow (k + 1) =
      combine40 shake256_320Bytes (shake256ZeroRow k) (shake256ZeroRow k) := by
  have hs := shake256ZeroRow_size k (by omega)
  change shake256ZeroRow (k + 1) =
    combine40 (keccakSponge320Bytes SHAKE256_SUFFIX) (shake256ZeroRow k) (shake256ZeroRow k)
  rw [combine40_eq_compress80 SHAKE256_SUFFIX _ _ hs hs]
  have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hg : k / 4 < 16 := by omega
  rw [hk]
  generalize k / 4 = g at hg
  generalize k % 4 = r at hr
  match g, hg with
  | 0, _ => exact shake256ZeroRow_step_0 r hr
  | 1, _ => exact shake256ZeroRow_step_1 r hr
  | 2, _ => exact shake256ZeroRow_step_2 r hr
  | 3, _ => exact shake256ZeroRow_step_3 r hr
  | 4, _ => exact shake256ZeroRow_step_4 r hr
  | 5, _ => exact shake256ZeroRow_step_5 r hr
  | 6, _ => exact shake256ZeroRow_step_6 r hr
  | 7, _ => exact shake256ZeroRow_step_7 r hr
  | 8, _ => exact shake256ZeroRow_step_8 r hr
  | 9, _ => exact shake256ZeroRow_step_9 r hr
  | 10, _ => exact shake256ZeroRow_step_10 r hr
  | 11, _ => exact shake256ZeroRow_step_11 r hr
  | 12, _ => exact shake256ZeroRow_step_12 r hr
  | 13, _ => exact shake256ZeroRow_step_13 r hr
  | 14, _ => exact shake256ZeroRow_step_14 r hr
  | 15, _ => exact shake256ZeroRow_step_15 r hr
  | _ + 16, hg => omega

theorem keccakZeroRow_succ (k : Nat) (h : k < 64) :
    keccakZeroRow (k + 1) =
      combine40 keccak320Bytes (keccakZeroRow k) (keccakZeroRow k) := by
  have hs := keccakZeroRow_size k (by omega)
  change keccakZeroRow (k + 1) =
    combine40 (keccakSponge320Bytes KECCAK_LEGACY_SUFFIX) (keccakZeroRow k) (keccakZeroRow k)
  rw [combine40_eq_compress80 KECCAK_LEGACY_SUFFIX _ _ hs hs]
  have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hg : k / 4 < 16 := by omega
  rw [hk]
  generalize k / 4 = g at hg
  generalize k % 4 = r at hr
  match g, hg with
  | 0, _ => exact keccakZeroRow_step_0 r hr
  | 1, _ => exact keccakZeroRow_step_1 r hr
  | 2, _ => exact keccakZeroRow_step_2 r hr
  | 3, _ => exact keccakZeroRow_step_3 r hr
  | 4, _ => exact keccakZeroRow_step_4 r hr
  | 5, _ => exact keccakZeroRow_step_5 r hr
  | 6, _ => exact keccakZeroRow_step_6 r hr
  | 7, _ => exact keccakZeroRow_step_7 r hr
  | 8, _ => exact keccakZeroRow_step_8 r hr
  | 9, _ => exact keccakZeroRow_step_9 r hr
  | 10, _ => exact keccakZeroRow_step_10 r hr
  | 11, _ => exact keccakZeroRow_step_11 r hr
  | 12, _ => exact keccakZeroRow_step_12 r hr
  | 13, _ => exact keccakZeroRow_step_13 r hr
  | 14, _ => exact keccakZeroRow_step_14 r hr
  | 15, _ => exact keccakZeroRow_step_15 r hr
  | _ + 16, hg => omega

/-- **Every row `0..=64` of `ZERO_HASHES_SHAKE256_40` equals `zeroRoot40 shake256_320Bytes k`.** -/
theorem shake256ZeroRow_eq (k : Nat) (h : k ≤ 64) :
    shake256ZeroRow k = zeroRoot40 shake256_320Bytes k := by
  induction k with
  | zero => exact shake256ZeroRow_zero
  | succ k ih => rw [shake256ZeroRow_succ k (by omega), ih (by omega)]; rfl

/-- **Every row `0..=64` of `ZERO_HASHES_KECCAK_40` equals `zeroRoot40 keccak320Bytes k`.** -/
theorem keccakZeroRow_eq (k : Nat) (h : k ≤ 64) :
    keccakZeroRow k = zeroRoot40 keccak320Bytes k := by
  induction k with
  | zero => exact keccakZeroRow_zero
  | succ k ih => rw [keccakZeroRow_succ k (by omega), ih (by omega)]; rfl

end Libssz.Merkle
