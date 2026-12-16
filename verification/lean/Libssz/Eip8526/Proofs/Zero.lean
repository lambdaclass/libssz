module
public import Libssz.Eip8526.Proofs.Basic
public import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize
@[expose] public section

/-!
# The `ZERO_HASHES_40` table

`crates/ssz-merkle/build.rs` computes the table with the reference compression at build time,
and the Rust code includes it as 65 literal 40-byte arrays. Here we prove that those bytes are
the roots of EthLib's 40-byte zero trees: row `k` is `zeroRoot combine40 zeroChunk40 k`.

Neither `build.rs` nor the Rust compression is trusted: the Lean kernel computes the 64
`combine40` with EthLib's SHAKE256 and compares them with the rows. This is the only place where
EthLib's SHAKE256 is evaluated; the tree proofs use the rows through `zeroRow40_eq`.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-- A row of the table, as EthLib `Bytes`. -/
def zeroRow40 (k : Nat) : Bytes := bytes (merkle8526.ZERO_HASHES_40.val[k]!).val

/-- Row 0 is the zero node. -/
theorem zeroRow40_zero : zeroRow40 0 = Eip8526.zeroChunk40 := by decide +kernel

/-- Each row is the `combine40` of the previous one with itself: 64 SHAKE256 computed by the Lean
kernel. -/
theorem zeroRow40_succ : ∀ k < 64, zeroRow40 (k + 1) =
    Eip8526.combine40 (zeroRow40 k) (zeroRow40 k) := by
  decide +kernel

/-- **Row `k` is the root of the 40-byte zero tree of height `k`.** -/
theorem zeroRow40_eq (k : Nat) (h : k ≤ 64) :
    zeroRow40 k = zeroRoot Eip8526.combine40 Eip8526.zeroChunk40 k := by
  induction k with
  | zero => exact zeroRow40_zero
  | succ k ih => rw [zeroRow40_succ k (by omega), ih (by omega), zeroRoot_succ]

/-- **Row `k` is EthLib's `zeroSubtree40 k`.** -/
theorem zeroRow40_eq_zeroSubtree40 (k : Nat) (h : k ≤ 64) :
    zeroRow40 k = Eip8526.zeroSubtree40 k := by
  rw [zeroRow40_eq k h, Eip8526.zeroSubtree40_eq]

end Libssz.Eip8526
