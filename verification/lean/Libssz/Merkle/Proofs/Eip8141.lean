module
public import Libssz.Merkle.Proofs.Eip8141Decode
public import EthLib.Serialization.Proofs.Ssz.Codec.Binding40
@[expose] public section

/-!
# End-to-End Collision Resistance for EIP-8141 SSZ-40

Composes:
1. Pure-Rust scalar `Keccak-f[1600]` 80B → 40B compression equivalence against `EthLib`'s
   FIPS 202 sponge (`Keccak40.lean`, `Zero40.lean`, `Hasher40.lean`),
2. 40-byte Merkleization and packing refinement (`Tree40.lean`, `Pack40.lean`, `Eip8141Root.lean`),
3. Canonical SSZ decoding soundness and `CommitmentSized` (`Eip8141Decode.lean`),
4. `EthLib`'s SSZ round-trip theorem (`roundTrip_of_encoding`) and constructive 40-byte
   collision extractor (`deserialize_hashTreeRoot40_binding`),

to prove end-to-end collision resistance directly for all 8 monomorphic Rust entry points:
`{checked_tx_root, checked_receipt_root} × {shake256, keccak320} × {padded32, packed40}`.

Also proves non-vacuity on concrete canonical EIP-8141 `Transaction` and `Receipt` byte
slices so the preconditions of every headline theorem are verified satisfiable.
-/

set_option maxHeartbeats 1200000

open Aeneas Aeneas.Std Result WP
open libssz_merkle
open Libssz.Proofs
open Libssz.Merkle
open EthLib.Serialization.Ssz
open EthLib.Cryptography.Hash.Keccak (shake256_320Bytes keccak320Bytes
  shake256_320Bytes_size keccak320Bytes_size)

namespace Libssz.Merkle.Eip8141

/-! ## Generic Refinement for Checked Entry Points -/

theorem checked_transaction_root_40.spec {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : merkle40.PackingMode40) (raw : Slice Std.U8) :
    eip8141.checked_transaction_root_40 inst h mode raw ⦃ res =>
      ∀ root, res = .Ok root →
        ∃ tx,
          deserialize transactionDesc (bytes raw.val) = .ok (transactionToValue tx) ∧
          CommitmentSized transactionDesc (transactionToValue tx) ∧
          hashTreeRoot40 (PackingMode40.toSpec mode) hash transactionDesc
            (transactionToValue tx) = .ok (bytes root.val) ⦄ := by
  unfold eip8141.checked_transaction_root_40
  step with decode_transaction.spec raw as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok tx =>
    rcases hr tx rfl with ⟨ htb, hser ⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with transaction_root_40.spec inst h hl mode tx htb as ⟨ rroot, r1, hr_eq, hroot ⟩
    subst hr_eq
    rename_i root heq
    cases heq
    exact ⟨ tx,
      roundTrip_of_encoding transactionDesc_wellFormed hser,
      transactionToValue_commitmentSized tx htb,
      hroot ⟩

theorem checked_receipt_root_40.spec {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : merkle40.PackingMode40) (raw : Slice Std.U8) :
    eip8141.checked_receipt_root_40 inst h mode raw ⦃ res =>
      ∀ root, res = .Ok root →
        ∃ rec,
          deserialize receiptDesc (bytes raw.val) = .ok (receiptToValue rec) ∧
          CommitmentSized receiptDesc (receiptToValue rec) ∧
          hashTreeRoot40 (PackingMode40.toSpec mode) hash receiptDesc
            (receiptToValue rec) = .ok (bytes root.val) ⦄ := by
  unfold eip8141.checked_receipt_root_40
  step with decode_receipt.spec raw as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok rec =>
    rcases hr rec rfl with ⟨ hrb, hser ⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with receipt_root_40.spec inst h hl mode rec hrb as ⟨ rroot, r1, hr_eq, hroot ⟩
    subst hr_eq
    rename_i root heq
    cases heq
    exact ⟨ rec,
      roundTrip_of_encoding receiptDesc_wellFormed hser,
      receiptToValue_commitmentSized rec hrb,
      hroot ⟩

/-! ## Generic End-to-End Collision Resistance Theorems -/

/-- Generic end-to-end collision resistance for `checked_transaction_root_40`. -/
theorem checked_transaction_root_40_binding {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h) (hw : Width40 hash)
    (mode : merkle40.PackingMode40) (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_transaction_root_40 inst h mode raw1 = ok (.Ok root))
    (h2 : eip8141.checked_transaction_root_40 inst h mode raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 hash a b := by
  have hs1 := checked_transaction_root_40.spec inst h hl mode raw1
  have hs2 := checked_transaction_root_40.spec inst h hl mode raw2
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 root rfl with ⟨ tx1, hd1, hsz1, hr1 ⟩
  rcases hs2 root rfl with ⟨ tx2, hd2, hsz2, hr2 ⟩
  rcases deserialize_hashTreeRoot40_binding (PackingMode40.toSpec mode) hash hw
      transactionDesc_wellFormed hd1 hd2 hsz1 hsz2 hr1 hr2 with heq | ⟨ a, b, _, hcol ⟩
  · exact .inl heq
  · exact .inr ⟨ a, b, hcol ⟩

/-- Generic end-to-end collision resistance for `checked_receipt_root_40`. -/
theorem checked_receipt_root_40_binding {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h) (hw : Width40 hash)
    (mode : merkle40.PackingMode40) (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_receipt_root_40 inst h mode raw1 = ok (.Ok root))
    (h2 : eip8141.checked_receipt_root_40 inst h mode raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 hash a b := by
  have hs1 := checked_receipt_root_40.spec inst h hl mode raw1
  have hs2 := checked_receipt_root_40.spec inst h hl mode raw2
  rw [h1, WP.spec_ok] at hs1
  rw [h2, WP.spec_ok] at hs2
  rcases hs1 root rfl with ⟨ rec1, hd1, hsz1, hr1 ⟩
  rcases hs2 root rfl with ⟨ rec2, hd2, hsz2, hr2 ⟩
  rcases deserialize_hashTreeRoot40_binding (PackingMode40.toSpec mode) hash hw
      receiptDesc_wellFormed hd1 hd2 hsz1 hsz2 hr1 hr2 with heq | ⟨ a, b, _, hcol ⟩
  · exact .inl heq
  · exact .inr ⟨ a, b, hcol ⟩

/-! ## Concrete Monomorphic Entry Points -/

/-- Collision resistance: `Transaction`, `SHAKE256-320`, `padded32`. -/
theorem checked_tx_root_shake256_padded32_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_tx_root_shake256_padded32 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_tx_root_shake256_padded32 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 shake256_320Bytes a b :=
  checked_transaction_root_40_binding _ () Shake256Hasher40.lawful shake256_320Bytes_size
    .Padded32 raw1 raw2 root h1 h2

/-- Collision resistance: `Transaction`, `SHAKE256-320`, `packed40`. -/
theorem checked_tx_root_shake256_packed40_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_tx_root_shake256_packed40 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_tx_root_shake256_packed40 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 shake256_320Bytes a b :=
  checked_transaction_root_40_binding _ () Shake256Hasher40.lawful shake256_320Bytes_size
    .Packed40 raw1 raw2 root h1 h2

/-- Collision resistance: `Transaction`, `Keccak-320`, `padded32`. -/
theorem checked_tx_root_keccak320_padded32_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_tx_root_keccak320_padded32 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_tx_root_keccak320_padded32 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 keccak320Bytes a b :=
  checked_transaction_root_40_binding _ () Keccak40Hasher.lawful keccak320Bytes_size
    .Padded32 raw1 raw2 root h1 h2

/-- Collision resistance: `Transaction`, `Keccak-320`, `packed40`. -/
theorem checked_tx_root_keccak320_packed40_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_tx_root_keccak320_packed40 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_tx_root_keccak320_packed40 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 keccak320Bytes a b :=
  checked_transaction_root_40_binding _ () Keccak40Hasher.lawful keccak320Bytes_size
    .Packed40 raw1 raw2 root h1 h2

/-- Collision resistance: `Receipt`, `SHAKE256-320`, `padded32`. -/
theorem checked_receipt_root_shake256_padded32_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_receipt_root_shake256_padded32 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_receipt_root_shake256_padded32 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 shake256_320Bytes a b :=
  checked_receipt_root_40_binding _ () Shake256Hasher40.lawful shake256_320Bytes_size
    .Padded32 raw1 raw2 root h1 h2

/-- Collision resistance: `Receipt`, `SHAKE256-320`, `packed40`. -/
theorem checked_receipt_root_shake256_packed40_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_receipt_root_shake256_packed40 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_receipt_root_shake256_packed40 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 shake256_320Bytes a b :=
  checked_receipt_root_40_binding _ () Shake256Hasher40.lawful shake256_320Bytes_size
    .Packed40 raw1 raw2 root h1 h2

/-- Collision resistance: `Receipt`, `Keccak-320`, `padded32`. -/
theorem checked_receipt_root_keccak320_padded32_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_receipt_root_keccak320_padded32 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_receipt_root_keccak320_padded32 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 keccak320Bytes a b :=
  checked_receipt_root_40_binding _ () Keccak40Hasher.lawful keccak320Bytes_size
    .Padded32 raw1 raw2 root h1 h2

/-- Collision resistance: `Receipt`, `Keccak-320`, `packed40`. -/
theorem checked_receipt_root_keccak320_packed40_binding
    (raw1 raw2 : Slice Std.U8) (root : Node40)
    (h1 : eip8141.checked_receipt_root_keccak320_packed40 raw1 = ok (.Ok root))
    (h2 : eip8141.checked_receipt_root_keccak320_packed40 raw2 = ok (.Ok root)) :
    bytes raw1.val = bytes raw2.val ∨
      ∃ a b : ByteArray, Collision80 keccak320Bytes a b :=
  checked_receipt_root_40_binding _ () Keccak40Hasher.lawful keccak320Bytes_size
    .Packed40 raw1 raw2 root h1 h2

/-! ## Non-Vacuity Witnesses (Concrete Canonical EIP-8141 Transaction & Receipt) -/

section NonVacuity

unseal Result

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = ok x ∧ P x :=
  h.induction (P := fun t _ => ∃ x, t = Result.ok x ∧ P x)
    (fun v _ hv => ⟨ v, rfl, hv ⟩)
    (fun e _ _ hwp => by cases e; exact False.elim hwp)

end NonVacuity

private theorem slice_val_from (l : List Std.U8) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by
  have haux : ∀ (xs : List Std.U8), (Data.ListN.ListN.fromList xs).toList = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]
  exact haux l

/-- Minimal canonical 33-byte EIP-8141 `Receipt`:
selector `0x01` + `cumulative_gas_used = 0` (8B) + `payer = 0` (20B) + `off_receipts = 32` (4B). -/
def nonvacReceiptByte (i : Nat) : Std.U8 :=
  if i = 0 then 1#u8
  else if i = 29 then 32#u8
  else 0#u8

def nonvacReceiptBytes : List Std.U8 :=
  List.ofFn (n := 33) (fun i => nonvacReceiptByte i.val)

def nonvacReceiptSlice : Slice Std.U8 :=
  Slice.from nonvacReceiptBytes (by rw [nonvacReceiptBytes, List.length_ofFn]; scalar_tac)

private theorem nonvacReceipt_val : nonvacReceiptSlice.val = nonvacReceiptBytes :=
  slice_val_from nonvacReceiptBytes _

private theorem nonvacReceipt_len : nonvacReceiptSlice.val.length = 33 := by
  rw [nonvacReceipt_val, nonvacReceiptBytes, List.length_ofFn]

private theorem nonvacReceipt_get (k : Nat) (hk : k < 33) :
    nonvacReceiptSlice.val[k]'(by rw [nonvacReceipt_len]; exact hk) = nonvacReceiptByte k := by
  have hq : nonvacReceiptSlice.val[k]? = some (nonvacReceiptByte k) := by
    rw [nonvacReceipt_val, nonvacReceiptBytes, List.getElem?_ofFn]
    simp [hk]
  rw [List.getElem?_eq_getElem (by rw [nonvacReceipt_len]; exact hk)] at hq
  exact Option.some.inj hq

/-- Minimal canonical 145-byte EIP-8141 `Transaction`:
header `[8, 0, 0, 0, 145, 0, 0, 0]` (8B) + selector `0x01` (1B) +
136-byte `BasicFrameTransactionPayload` with all fixed fields zero and offsets `136, 136, 136`. -/
def nonvacTxByte (i : Nat) : Std.U8 :=
  if i = 0 then 8#u8
  else if i = 4 then 145#u8
  else if i = 8 then 1#u8
  else if i = 41 ∨ i = 73 ∨ i = 141 then 136#u8
  else 0#u8

def nonvacTxBytes : List Std.U8 :=
  List.ofFn (n := 145) (fun i => nonvacTxByte i.val)

def nonvacTxSlice : Slice Std.U8 :=
  Slice.from nonvacTxBytes (by rw [nonvacTxBytes, List.length_ofFn]; scalar_tac)

private theorem nonvacTx_val : nonvacTxSlice.val = nonvacTxBytes :=
  slice_val_from nonvacTxBytes _

private theorem nonvacTx_len : nonvacTxSlice.val.length = 145 := by
  rw [nonvacTx_val, nonvacTxBytes, List.length_ofFn]

private theorem nonvacTx_get (k : Nat) (hk : k < 145) :
    nonvacTxSlice.val[k]'(by rw [nonvacTx_len]; exact hk) = nonvacTxByte k := by
  have hq : nonvacTxSlice.val[k]? = some (nonvacTxByte k) := by
    rw [nonvacTx_val, nonvacTxBytes, List.getElem?_ofFn]
    simp [hk]
  rw [List.getElem?_eq_getElem (by rw [nonvacTx_len]; exact hk)] at hq
  exact Option.some.inj hq

private theorem readUint4_eval (l : List Std.U8) (off : Nat) (b0 b1 b2 b3 : Std.U8)
    (h0 : l[off]? = some b0) (h1 : l[off + 1]? = some b1)
    (h2 : l[off + 2]? = some b2) (h3 : l[off + 3]? = some b3) :
    readUint (bytes l) off 4 = b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
  rw [readUint_succ, readUint_succ, readUint_succ, readUint_succ, readUint_zero]
  have g : ∀ (idx : Nat) (b : Std.U8), l[idx]? = some b → ((bytes l)[idx]?.getD (0 : UInt8)).toNat = b.val := by
    intro idx b h
    simp [bytes, h]
  rw [g off b0 h0, g (off + 1) b1 h1,
      g (off + 1 + 1) b2 (by simpa [Nat.add_assoc] using h2),
      g (off + 1 + 1 + 1) b3 (by simpa [Nat.add_assoc] using h3)]
  omega

private theorem decode_nonvacReceipt_ok :
    ∃ rec, eip8141.decode_receipt nonvacReceiptSlice = ok (.Ok rec) := by
  have hlen : nonvacReceiptSlice.val.length = 33 := nonvacReceipt_len
  have hspec : eip8141.decode_receipt nonvacReceiptSlice ⦃ res => ∃ rec, res = .Ok rec ⦄ := by
    unfold eip8141.decode_receipt
    step as ⟨ bemp, hbemp ⟩
    have hne : bemp ≠ true := by
      intro ht; rw [ht] at hbemp; simp [Slice.length, hlen] at hbemp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ sel, hsel ⟩
    have hsel1 : sel = eip8141.UNION_SELECTOR_BASIC := by
      rw [hsel, nonvacReceipt_get 0 (by decide)]
      simp [nonvacReceiptByte, eip8141.UNION_SELECTOR_BASIC]
    simp only [hsel1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ tailSlice, htail_val, htail_len ⟩
    have htail32 : tailSlice.val.length = 32 := by
      rw [htail_val, List.length_drop, hlen]
    unfold eip8141.decode_frame_tx_receipt
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hlt_max : ¬ (UScalar.cast .U64 (Slice.len tailSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len tailSlice).val = 32 := by simp [Slice.len, htail32]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hlt_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hnot_lt32 : ¬ (Slice.len tailSlice < 32#usize) := by
      have : (Slice.len tailSlice).val = 32 := by simp [Slice.len, htail32]
      scalar_tac
    simp only [hnot_lt32, ↓reduceIte]
    step with read_u32_le.spec tailSlice 28#usize (by rw [htail32]; decide) as ⟨ o_recs, ho_val, _ ⟩
    have htg : ∀ k (hk : k < 32), tailSlice.val[k]? = some (nonvacReceiptByte (k + 1)) := by
      intro k hk
      rw [htail_val, List.getElem?_drop, nonvacReceipt_val, nonvacReceiptBytes, List.getElem?_ofFn]
      simp [hk, show 1 + k = k + 1 by omega]
    have ho32 : o_recs = 32#usize := by
      apply UScalar.eq_of_val_eq
      rw [ho_val]
      rw [readUint4_eval tailSlice.val 28 (nonvacReceiptByte 29) (nonvacReceiptByte 30)
          (nonvacReceiptByte 31) (nonvacReceiptByte 32)
          (htg 28 (by decide)) (htg 29 (by decide)) (htg 30 (by decide)) (htg 31 (by decide))]
      decide
    simp only [ho32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hnot_gt32 : ¬ (32#usize > Slice.len tailSlice) := by
      have : (Slice.len tailSlice).val = 32 := by simp [Slice.len, htail32]
      scalar_tac
    simp only [hnot_gt32, ↓reduceIte]
    step with read_u64_le.spec tailSlice 0#usize (by rw [htail32]; decide) as ⟨ cgas, _, _ ⟩
    step with read_bytes20.spec tailSlice 8#usize (by rw [htail32]; decide) as ⟨ payer, _ ⟩
    step as ⟨ recSlice, hrec_val, hrec_len ⟩
    have hrec0 : recSlice.val.length = 0 := by rw [hrec_val, List.length_drop, htail32]
    unfold eip8141.decode_var_list_offsets
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hrec_max : ¬ (UScalar.cast .U64 (Slice.len recSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len recSlice).val = 0 := by simp [Slice.len, hrec0]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hrec_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ brec_emp, hbrec ⟩
    have hbrec_t : brec_emp = true := by
      have : recSlice.length = 0 := hrec0
      simpa [this] using hbrec
    simp only [hbrec_t, ↓reduceIte, bind_ok]
    step with MIN_FRAME_RECEIPT_ITEM.spec as ⟨ minItem, hminItem ⟩
    step with list_capacity.spec _ _ minItem (by omega) as ⟨ cap, _ ⟩
    unfold eip8141.decode_frame_tx_receipt_loop
    simp [bind_ok]
  rcases ok_of_spec hspec with ⟨ r, hr, rec, rfl ⟩
  exact ⟨ rec, hr ⟩

/-- **Non-vacuity**: every concrete `checked_receipt_root_*` entry point accepts
`nonvacReceiptSlice` and produces a concrete 40-byte root matching `EthLib`. -/
theorem checked_receipt_root_40_nonvacuous {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : merkle40.PackingMode40) :
    ∃ root : Node40, eip8141.checked_receipt_root_40 inst h mode nonvacReceiptSlice = ok (.Ok root) := by
  rcases decode_nonvacReceipt_ok with ⟨ rec, hdec ⟩
  have hds := decode_receipt.spec nonvacReceiptSlice
  rw [hdec, WP.spec_ok] at hds
  rcases hds rec rfl with ⟨ hrb, _ ⟩
  have hrs := receipt_root_40.spec inst h hl mode rec hrb
  have hcomb : eip8141.checked_receipt_root_40 inst h mode nonvacReceiptSlice =
      eip8141.receipt_root_40 inst h mode rec := by
    unfold eip8141.checked_receipt_root_40
    rw [hdec]
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hcomb]
  rcases ok_of_spec hrs with ⟨ r, hr, root, rfl, _ ⟩
  exact ⟨ root, hr ⟩

private theorem decode_nonvacTx_ok :
    ∃ tx, eip8141.decode_transaction nonvacTxSlice = ok (.Ok tx) := by
  have htx145 : nonvacTxSlice.val.length = 145 := nonvacTx_len
  have htxg : ∀ k (hk : k < 145), nonvacTxSlice.val[k]? = some (nonvacTxByte k) := by
    intro k hk
    rw [nonvacTx_val, nonvacTxBytes, List.getElem?_ofFn]; simp [hk]
  have hspec : eip8141.decode_transaction nonvacTxSlice ⦃ res => ∃ tx, res = .Ok tx ⦄ := by
    unfold eip8141.decode_transaction
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hlt_max : ¬ (UScalar.cast .U64 (Slice.len nonvacTxSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len nonvacTxSlice).val = 145 := by simp [Slice.len, htx145]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hlt_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hnot_lt8 : ¬ (Slice.len nonvacTxSlice < 8#usize) := by
      have : (Slice.len nonvacTxSlice).val = 145 := by simp [Slice.len, htx145]
      scalar_tac
    simp only [hnot_lt8, ↓reduceIte]
    step with read_u32_le.spec nonvacTxSlice 0#usize (by rw [htx145]; decide) as ⟨ o_pay, hop_val, _ ⟩
    step with read_u32_le.spec nonvacTxSlice 4#usize (by rw [htx145]; decide) as ⟨ o_prf, hopr_val, _ ⟩
    have ho8 : o_pay = 8#usize := by
      apply UScalar.eq_of_val_eq; rw [hop_val]
      rw [readUint4_eval nonvacTxSlice.val 0 (nonvacTxByte 0) (nonvacTxByte 1)
          (nonvacTxByte 2) (nonvacTxByte 3)
          (htxg 0 (by decide)) (htxg 1 (by decide)) (htxg 2 (by decide)) (htxg 3 (by decide))]
      decide
    have ho145 : o_prf = 145#usize := by
      apply UScalar.eq_of_val_eq; rw [hopr_val]
      rw [readUint4_eval nonvacTxSlice.val 4 (nonvacTxByte 4) (nonvacTxByte 5)
          (nonvacTxByte 6) (nonvacTxByte 7)
          (htxg 4 (by decide)) (htxg 5 (by decide)) (htxg 6 (by decide)) (htxg 7 (by decide))]
      decide
    simp only [ho8, ho145, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hnot_lt145 : ¬ (145#usize < 8#usize) := by decide
    have hnot_gt145 : ¬ (145#usize > Slice.len nonvacTxSlice) := by
      have : (Slice.len nonvacTxSlice).val = 145 := by simp [Slice.len, htx145]
      scalar_tac
    simp only [hnot_lt145, hnot_gt145, ↓reduceIte]
    step as ⟨ paySlice, hpay_val, hpay_len ⟩
    have hpay137 : paySlice.val.length = 137 := by
      rw [hpay_val, List.slice, List.length_take, List.length_drop, htx145]; decide
    have hpayg : ∀ k (hk : k < 137), paySlice.val[k]? = some (nonvacTxByte (k + 8)) := by
      intro k hk
      rw [hpay_val, List.slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      have := htxg (8 + k) (by omega)
      simpa [Nat.add_comm] using this
    unfold eip8141.decode_transaction_payload
    step as ⟨ bemp_p, hbemp_p ⟩
    have hne_p : bemp_p ≠ true := by
      intro ht; rw [ht] at hbemp_p; simp [Slice.length, hpay137] at hbemp_p
    simp only [hne_p, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ sel_p, hsel_p ⟩
    have hsel_p1 : sel_p = eip8141.UNION_SELECTOR_BASIC := by
      have hq := hpayg 0 (by decide)
      rw [List.getElem?_eq_getElem (by omega), ← hsel_p] at hq
      rw [Option.some.inj hq]
      simp [nonvacTxByte, eip8141.UNION_SELECTOR_BASIC]
    simp only [hsel_p1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ btxSlice, hbtx_val, hbtx_len ⟩
    have hbtx136 : btxSlice.val.length = 136 := by
      rw [hbtx_val, List.length_drop, hpay137]
    have hbtxg : ∀ k (hk : k < 136), btxSlice.val[k]? = some (nonvacTxByte (k + 9)) := by
      intro k hk
      rw [hbtx_val, List.getElem?_drop]
      have := hpayg (1 + k) (by omega)
      simpa [show 1 + k + 8 = k + 9 by omega] using this
    unfold eip8141.decode_basic_tx_payload
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hbtx_max : ¬ (UScalar.cast .U64 (Slice.len btxSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len btxSlice).val = 136 := by simp [Slice.len, hbtx136]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hbtx_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hnot_lt136 : ¬ (Slice.len btxSlice < 136#usize) := by
      have : (Slice.len btxSlice).val = 136 := by simp [Slice.len, hbtx136]
      scalar_tac
    simp only [hnot_lt136, ↓reduceIte]
    step with read_u32_le.spec btxSlice 32#usize (by rw [hbtx136]; decide) as ⟨ o_nk, honk_v, _ ⟩
    step with read_u32_le.spec btxSlice 64#usize (by rw [hbtx136]; decide) as ⟨ o_fr, hofr_v, _ ⟩
    step with read_u32_le.spec btxSlice 132#usize (by rw [hbtx136]; decide) as ⟨ o_bl, hobl_v, _ ⟩
    have honk136 : o_nk = 136#usize := by
      apply UScalar.eq_of_val_eq; rw [honk_v]
      rw [readUint4_eval btxSlice.val 32 (nonvacTxByte 41) (nonvacTxByte 42)
          (nonvacTxByte 43) (nonvacTxByte 44)
          (hbtxg 32 (by decide)) (hbtxg 33 (by decide)) (hbtxg 34 (by decide)) (hbtxg 35 (by decide))]
      decide
    have hofr136 : o_fr = 136#usize := by
      apply UScalar.eq_of_val_eq; rw [hofr_v]
      rw [readUint4_eval btxSlice.val 64 (nonvacTxByte 73) (nonvacTxByte 74)
          (nonvacTxByte 75) (nonvacTxByte 76)
          (hbtxg 64 (by decide)) (hbtxg 65 (by decide)) (hbtxg 66 (by decide)) (hbtxg 67 (by decide))]
      decide
    have hobl136 : o_bl = 136#usize := by
      apply UScalar.eq_of_val_eq; rw [hobl_v]
      rw [readUint4_eval btxSlice.val 132 (nonvacTxByte 141) (nonvacTxByte 142)
          (nonvacTxByte 143) (nonvacTxByte 144)
          (hbtxg 132 (by decide)) (hbtxg 133 (by decide)) (hbtxg 134 (by decide)) (hbtxg 135 (by decide))]
      decide
    simp only [honk136, hofr136, hobl136, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hnot_lt_eq : ¬ (136#usize < 136#usize) := by decide
    have hnot_gt136 : ¬ (136#usize > Slice.len btxSlice) := by
      have : (Slice.len btxSlice).val = 136 := by simp [Slice.len, hbtx136]
      scalar_tac
    simp only [hnot_lt_eq, hnot_gt136, ↓reduceIte]
    step with read_bytes32.spec btxSlice 0#usize (by rw [hbtx136]; decide) as ⟨ cid, _ ⟩
    step with read_u64_le.spec btxSlice 36#usize (by rw [hbtx136]; decide) as ⟨ nonce, _, _ ⟩
    step with read_bytes20.spec btxSlice 44#usize (by rw [hbtx136]; decide) as ⟨ sender, _ ⟩
    step with read_bytes32.spec btxSlice 68#usize (by rw [hbtx136]; decide) as ⟨ mfee, _ ⟩
    step with read_bytes32.spec btxSlice 100#usize (by rw [hbtx136]; decide) as ⟨ pfee, _ ⟩
    step as ⟨ nkSlice, hnk_val, _ ⟩
    have hnk0 : nkSlice.val.length = 0 := by rw [hnk_val, List.slice, List.length_take, List.length_drop, hbtx136]; rfl
    unfold eip8141.decode_uint256_list
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hnk_max : ¬ (UScalar.cast .U64 (Slice.len nkSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len nkSlice).val = 0 := by simp [Slice.len, hnk0]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hnk_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hnk_len0 : Slice.len nkSlice = 0#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hnk0]
    simp only [hnk_len0]
    step as ⟨ rem1, hrem1 ⟩
    have hrem1_0 : rem1 = 0#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simp only [hrem1_0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ cnt1, hcnt1 ⟩
    have hcnt1_0 : cnt1 = 0#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simp only [hcnt1_0]
    unfold eip8141.decode_uint256_list_loop
    have hnot00 : ¬ (0#usize < 0#usize) := by decide
    simp only [hnot00, ↓reduceIte, bind_ok]
    step as ⟨ frSlice, hfr_val, _ ⟩
    have hfr0 : frSlice.val.length = 0 := by rw [hfr_val, List.slice, List.length_take, List.length_drop, hbtx136]; rfl
    unfold eip8141.decode_var_list_offsets
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hfr_max : ¬ (UScalar.cast .U64 (Slice.len frSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len frSlice).val = 0 := by simp [Slice.len, hfr0]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hfr_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ bfr_emp, hbfr ⟩
    have hbfr_t : bfr_emp = true := by simpa [Slice.length, hfr0] using hbfr
    simp only [hbfr_t, ↓reduceIte, bind_ok]
    step with MIN_FRAME_ITEM.spec as ⟨ minItem, hminItem ⟩
    step with list_capacity.spec _ _ minItem (by omega) as ⟨ cap, _ ⟩
    unfold eip8141.decode_basic_tx_payload_loop
    have hnot0_new : ¬ (0#usize < alloc.vec.Vec.len (alloc.vec.Vec.new Std.Usize)) := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.new]
    simp only [hnot0_new, ↓reduceIte, bind_ok]
    step as ⟨ blSlice, hbl_val, _ ⟩
    have hbl0 : blSlice.val.length = 0 := by rw [hbl_val, List.length_drop, hbtx136]
    unfold eip8141.decode_bytes32_list
    unfold eip8141.check_ssz_len
    simp only [lift, bind_ok]
    have hbl_max : ¬ (UScalar.cast .U64 (Slice.len blSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len blSlice).val = 0 := by simp [Slice.len, hbl0]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hbl_max, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hbl_len0 : Slice.len blSlice = 0#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hbl0]
    simp only [hbl_len0]
    step as ⟨ rem2, hrem2 ⟩
    have hrem2_0 : rem2 = 0#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simp only [hrem2_0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ cnt2, hcnt2 ⟩
    have hcnt2_0 : cnt2 = 0#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simp only [hcnt2_0]
    unfold eip8141.decode_bytes32_list_loop0
    simp only [hnot00, ↓reduceIte, bind_ok]
    step as ⟨ prfSlice, hprf_val, _ ⟩
    have hprf0 : prfSlice.val.length = 0 := by rw [hprf_val, List.length_drop, htx145]
    have hprf_max : ¬ (UScalar.cast .U64 (Slice.len prfSlice) ≥ eip8141.MAX_SSZ_BYTES) := by
      have h1 : (Slice.len prfSlice).val = 0 := by simp [Slice.len, hprf0]
      have h2 : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by simp [eip8141.MAX_SSZ_BYTES]
      scalar_tac
    simp only [hprf_max, ↓reduceIte, bind_ok]
    step as ⟨ bprf_emp, hbprf ⟩
    have hbprf_t : bprf_emp = true := by simpa [Slice.length, hprf0] using hbprf
    simp only [hbprf_t, ↓reduceIte, bind_ok]
    unfold eip8141.decode_transaction_loop
    simp only [hnot0_new, ↓reduceIte, bind_ok, WP.spec_ok]
    exact ⟨ _, rfl ⟩
  rcases ok_of_spec hspec with ⟨ r, hr, tx, rfl ⟩
  exact ⟨ tx, hr ⟩

/-- **Non-vacuity**: every concrete `checked_tx_root_*` entry point accepts
`nonvacTxSlice` and produces a concrete 40-byte root matching `EthLib`. -/
theorem checked_transaction_root_40_nonvacuous {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (mode : merkle40.PackingMode40) :
    ∃ root : Node40, eip8141.checked_transaction_root_40 inst h mode nonvacTxSlice = ok (.Ok root) := by
  rcases decode_nonvacTx_ok with ⟨ tx, hdec ⟩
  have hds := decode_transaction.spec nonvacTxSlice
  rw [hdec, WP.spec_ok] at hds
  rcases hds tx rfl with ⟨ htb, _ ⟩
  have hrs := transaction_root_40.spec inst h hl mode tx htb
  have hcomb : eip8141.checked_transaction_root_40 inst h mode nonvacTxSlice =
      eip8141.transaction_root_40 inst h mode tx := by
    unfold eip8141.checked_transaction_root_40
    rw [hdec]
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hcomb]
  rcases ok_of_spec hrs with ⟨ r, hr, root, rfl, _ ⟩
  exact ⟨ root, hr ⟩

end Libssz.Merkle.Eip8141
