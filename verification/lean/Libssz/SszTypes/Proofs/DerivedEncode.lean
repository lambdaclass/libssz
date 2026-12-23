module
public import Libssz.SszTypes.Proofs.FixedItems
@[expose] public section

/-!
# The encode of the other derived fixed-size containers, and of lists of them

Nine more containers derive `SszEncode`, and each is fixed-size:

* the tree's `Checkpoint`, `Fork`, `BeaconBlockHeader` and `Validator`, the items of the
  lists and the fields of `BeaconState`. Their encode is the codec's, field by field, so each
  theorem goes through the codec's copy of the value;
* `Eth1Data`, `VoluntaryExit`, `SignedVoluntaryExit`, `SignedBeaconBlockHeader` and
  `ProposerSlashing`, from the types' `verif_example.rs`.

For each one, `ssz_append` appends EthLib's encoding, and `ssz_append_fixed_slice` appends
the encodings of the items, through `derived_append_fixed_slice.spec`. With the latter, the
encode of `SszList`, `SszVector` and `ProgressiveList` of each container follows from the
generic theorems of `Instances.lean`.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
open Libssz.Merkle

namespace Libssz.SszTypes

/-! ## The tree's containers, as the codec's -/

/-- A `Fork` of the tree extraction, as one of the codec extraction. -/
def forkC (x : libssz_merkle.verif_example.Fork) : libssz_codec.verif_example.Fork :=
  ⟨x.previous_version, x.current_version, x.epoch⟩

/-- A `BeaconBlockHeader` of the tree extraction, as one of the codec extraction. -/
def bbhC (x : libssz_merkle.verif_example.BeaconBlockHeader) :
    libssz_codec.verif_example.BeaconBlockHeader :=
  ⟨x.slot, x.proposer_index, x.parent_root, x.state_root, x.body_root⟩

/-- A `Validator` of the tree extraction, as one of the codec extraction. -/
def valC (x : libssz_merkle.verif_example.Validator) : libssz_codec.verif_example.Validator :=
  ⟨x.pubkey, x.withdrawal_credentials, x.effective_balance, x.slashed,
    x.activation_eligibility_epoch, x.activation_epoch, x.exit_epoch, x.withdrawable_epoch⟩

/-! ### `Checkpoint` -/

/-- A tree `Checkpoint` is written in place. -/
theorem mCheckpoint.has_write_fixed :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true :=
  Checkpoint.has_write_fixed

/-- A tree `Checkpoint` is fixed-size. -/
theorem mCheckpoint.is_fixed_size :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true :=
  Checkpoint.enc_is_fixed_size

/-- A tree `Checkpoint` takes 40 bytes. -/
theorem mCheckpoint.fixed_size :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 40#usize :=
  Checkpoint.enc_fixed_size

/-- `ssz_write_fixed` of the tree's `Checkpoint` writes its 40 bytes. -/
theorem mCheckpoint.ssz_write_fixed.bytes_spec (x : libssz_merkle.verif_example.Checkpoint)
    (out : Slice Std.U8) (h : out.length = 40) :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = cpEnc (cpC x) ⦄ := by
  rw [mCheckpoint.write_fixed_eq]
  exact Checkpoint.ssz_write_fixed.bytes_spec (cpC x) out h

/-- **Encode of the tree's `Checkpoint` ≡ EthLib.** -/
theorem mCheckpoint.encode.agrees (x : libssz_merkle.verif_example.Checkpoint)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 40 ≤ Usize.max) :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container cpNames cpFields) (cpV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [mCheckpoint.has_write_fixed, mCheckpoint.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (cpEnc (cpC x)) 40#usize buf (cpEnc_size _)
    (fun out ho => mCheckpoint.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, Checkpoint.ethlib_encode (cpC x), hb'⟩

/-! ### `Fork` -/

private theorem mFork.write_fixed_eq (x : libssz_merkle.verif_example.Fork) (out : Slice Std.U8) :
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out =
    libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_write_fixed (forkC x) out := by
  rw [libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_write_fixed,
    libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_write_fixed]
  have hm : libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed := rfl
  simp only [hm, Fork.has_write_fixed, bind_ok, ↓reduceIte]
  rfl

/-- A tree `Fork` is written in place. -/
theorem mFork.has_write_fixed :
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true :=
  Fork.has_write_fixed

/-- A tree `Fork` is fixed-size. -/
theorem mFork.is_fixed_size :
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true :=
  Fork.enc_is_fixed_size

/-- A tree `Fork` takes 16 bytes. -/
theorem mFork.fixed_size :
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.fixed_size = ok 16#usize :=
  Fork.enc_fixed_size

/-- `ssz_write_fixed` of the tree's `Fork` writes its 16 bytes. -/
theorem mFork.ssz_write_fixed.bytes_spec (x : libssz_merkle.verif_example.Fork)
    (out : Slice Std.U8) (h : out.length = 16) :
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = forkEnc (forkC x) ⦄ := by
  rw [mFork.write_fixed_eq]
  exact Fork.ssz_write_fixed.bytes_spec (forkC x) out h

/-- **Encode of the tree's `Fork` ≡ EthLib.** -/
theorem mFork.encode.agrees (x : libssz_merkle.verif_example.Fork)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 16 ≤ Usize.max) :
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container forkNames forkFields) (forkV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [mFork.has_write_fixed, mFork.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (forkEnc (forkC x)) 16#usize buf
    (forkEnc_size _) (fun out ho => mFork.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, Fork.ethlib_encode (forkC x), hb'⟩

/-! ### `BeaconBlockHeader` -/

private theorem mBBH.write_fixed_eq (x : libssz_merkle.verif_example.BeaconBlockHeader)
    (out : Slice Std.U8) :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed
      x out =
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed
      (bbhC x) out := by
  rw [libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed,
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed]
  have hm :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed :=
    rfl
  simp only [hm, BeaconBlockHeader.has_write_fixed, bind_ok, ↓reduceIte]
  rfl

/-- A tree `BeaconBlockHeader` is written in place. -/
theorem mBBH.has_write_fixed :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true :=
  BeaconBlockHeader.has_write_fixed

/-- A tree `BeaconBlockHeader` is fixed-size. -/
theorem mBBH.is_fixed_size :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true :=
  BeaconBlockHeader.enc_is_fixed_size

/-- A tree `BeaconBlockHeader` takes 112 bytes. -/
theorem mBBH.fixed_size :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 112#usize :=
  BeaconBlockHeader.enc_fixed_size

/-- `ssz_write_fixed` of the tree's `BeaconBlockHeader` writes its 112 bytes. -/
theorem mBBH.ssz_write_fixed.bytes_spec (x : libssz_merkle.verif_example.BeaconBlockHeader)
    (out : Slice Std.U8) (h : out.length = 112) :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed
      x out ⦃ out' => bytes out'.val = bbhEnc (bbhC x) ⦄ := by
  rw [mBBH.write_fixed_eq]
  exact BeaconBlockHeader.ssz_write_fixed.bytes_spec (bbhC x) out h

/-- **Encode of the tree's `BeaconBlockHeader` ≡ EthLib.** -/
theorem mBBH.encode.agrees (x : libssz_merkle.verif_example.BeaconBlockHeader)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 112 ≤ Usize.max) :
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container bbhNames bbhFields) (bbhV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [mBBH.has_write_fixed, mBBH.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (bbhEnc (bbhC x)) 112#usize buf
    (bbhEnc_size _) (fun out ho => mBBH.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, BeaconBlockHeader.ethlib_encode (bbhC x), hb'⟩

/-! ### `Validator` -/

private theorem mValidator.write_fixed_eq (x : libssz_merkle.verif_example.Validator)
    (out : Slice Std.U8) :
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out =
    libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_write_fixed (valC x)
      out := by
  rw [libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_write_fixed,
    libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_write_fixed]
  have hm : libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed := rfl
  simp only [hm, Validator.has_write_fixed, bind_ok, ↓reduceIte]
  rfl

/-- A tree `Validator` is written in place. -/
theorem mValidator.has_write_fixed :
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true :=
  Validator.has_write_fixed

/-- A tree `Validator` is fixed-size. -/
theorem mValidator.is_fixed_size :
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true :=
  Validator.enc_is_fixed_size

/-- A tree `Validator` takes 121 bytes. -/
theorem mValidator.fixed_size :
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 121#usize :=
  Validator.enc_fixed_size

/-- `ssz_write_fixed` of the tree's `Validator` writes its 121 bytes. -/
theorem mValidator.ssz_write_fixed.bytes_spec (x : libssz_merkle.verif_example.Validator)
    (out : Slice Std.U8) (h : out.length = 121) :
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = valEnc (valC x) ⦄ := by
  rw [mValidator.write_fixed_eq]
  exact Validator.ssz_write_fixed.bytes_spec (valC x) out h

/-- **Encode of the tree's `Validator` ≡ EthLib.** -/
theorem mValidator.encode.agrees (x : libssz_merkle.verif_example.Validator)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 121 ≤ Usize.max) :
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container valNames valFields) (valV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [mValidator.has_write_fixed, mValidator.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (valEnc (valC x)) 121#usize buf
    (valEnc_size _) (fun out ho => mValidator.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, Validator.ethlib_encode (valC x), hb'⟩

/-! ## The containers of the types -/

/-! ### `Eth1Data` -/

/-- What libssz writes for an `Eth1Data`: its three fields, 72 bytes. -/
def ethEnc (x : libssz_types.verif_example.Eth1Data) : Bytes :=
  bytes x.deposit_root.val ++ uintBytes 8 x.deposit_count.val ++ bytes x.block_hash.val

/-- An `Eth1Data` takes 72 bytes. -/
theorem ethEnc_size (x : libssz_types.verif_example.Eth1Data) : (ethEnc x).size = 72 := by
  simp [ethEnc, uintBytes_size]

/-- EthLib encodes an `Eth1Data` as `ethEnc`. -/
theorem Eth1Data.ethlib_encode (x : libssz_types.verif_example.Eth1Data) :
    serialize (.container ethNames ethFields) (ethV x) = .ok (ethEnc x) := by
  have hc : ethEnc x = concatParts [bytes x.deposit_root.val, uintBytes 8 x.deposit_count.val,
      bytes x.block_hash.val] := by
    simp [ethEnc, concatParts, Array.append_assoc]
  rw [ethV, ethFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, ArrayU8N.ser' 32 32#usize rfl (by decide) x.deposit_root,
      ex_ok_bind, serializeFields_cons, U64.ser x.deposit_count, ex_ok_bind,
      serializeFields_cons, ArrayU8N.ser' 32 32#usize rfl (by decide) x.block_hash, ex_ok_bind,
      serializeFields_nil]
    rfl
  · rw [← hc, ethEnc_size]; omega

/-- An `Eth1Data` is fixed-size. -/
theorem Eth1Data.is_fixed_size :
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true := by
  simp [libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size]

/-- An `Eth1Data` is written in place. -/
theorem Eth1Data.has_write_fixed :
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

/-- An `Eth1Data` takes 72 bytes. -/
theorem Eth1Data.fixed_size :
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 72#usize := by
  simp only [libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.fixed_size,
    Eth1Data.is_fixed_size, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of `Eth1Data` overwrites a 72-byte segment with `ethEnc x`. -/
theorem Eth1Data.ssz_write_fixed.bytes_spec (x : libssz_types.verif_example.Eth1Data)
    (out : Slice Std.U8) (h : out.length = 72) :
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = ethEnc x ⦄ := by
  unfold libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [Eth1Data.has_write_fixed, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with ArrayU8N.wr 32#usize (by simp) x.deposit_root a1 (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 32 := by rw [slice_len_of_bytes hc1]; simp
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a2, r2, back2, hal2, hrl2, hav2, hrv2, hback2 ⟩
  step with U64.ssz_write_fixed.bytes_spec x.deposit_count a2 (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 8 := by rw [slice_len_of_bytes hc2]; simp [uintBytes_size]
  step with ArrayU8N.wr 32#usize (by simp) x.block_hash r2 (by scalar_tac) as ⟨ c3, hc3 ⟩
  have hcl3 : c3.length = 32 := by rw [slice_len_of_bytes hc3]; simp
  have e2 := hback2 c2 c3 (by scalar_tac) (by scalar_tac)
  have e1 := hback1 c1 (back2 (c2, c3)) (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, e2.1, bytes_append, hc2, hc3, ethEnc]
  simp only [Array.append_assoc]

/-- **Encode of `Eth1Data` ≡ EthLib.** -/
theorem Eth1Data.encode.agrees (x : libssz_types.verif_example.Eth1Data)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 72 ≤ Usize.max) :
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container ethNames ethFields) (ethV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [Eth1Data.has_write_fixed, Eth1Data.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (ethEnc x) 72#usize buf (ethEnc_size x)
    (fun out ho => Eth1Data.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, Eth1Data.ethlib_encode x, hb'⟩

/-! ### `VoluntaryExit` -/

/-- What libssz writes for a `VoluntaryExit`: its two fields, 16 bytes. -/
def veEnc (x : libssz_types.verif_example.VoluntaryExit) : Bytes :=
  uintBytes 8 x.epoch.val ++ uintBytes 8 x.validator_index.val

/-- A `VoluntaryExit` takes 16 bytes. -/
theorem veEnc_size (x : libssz_types.verif_example.VoluntaryExit) : (veEnc x).size = 16 := by
  simp [veEnc, uintBytes_size]

/-- EthLib encodes a `VoluntaryExit` as `veEnc`. -/
theorem VoluntaryExit.ethlib_encode (x : libssz_types.verif_example.VoluntaryExit) :
    serialize (.container veNames veFields) (veV x) = .ok (veEnc x) := by
  have hc : veEnc x = concatParts [uintBytes 8 x.epoch.val, uintBytes 8 x.validator_index.val] :=
    by simp [veEnc, concatParts]
  rw [veV, veFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, U64.ser x.epoch, ex_ok_bind, serializeFields_cons,
      U64.ser x.validator_index, ex_ok_bind, serializeFields_nil]
    rfl
  · rw [← hc, veEnc_size]; omega

/-- A `VoluntaryExit` is fixed-size. -/
theorem VoluntaryExit.is_fixed_size :
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true := by
  simp [libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size]

/-- A `VoluntaryExit` is written in place. -/
theorem VoluntaryExit.has_write_fixed :
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

/-- A `VoluntaryExit` takes 16 bytes. -/
theorem VoluntaryExit.fixed_size :
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 16#usize := by
  simp only [libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.fixed_size,
    VoluntaryExit.is_fixed_size, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of `VoluntaryExit` overwrites a 16-byte segment with `veEnc x`. -/
theorem VoluntaryExit.ssz_write_fixed.bytes_spec (x : libssz_types.verif_example.VoluntaryExit)
    (out : Slice Std.U8) (h : out.length = 16) :
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = veEnc x ⦄ := by
  unfold libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [VoluntaryExit.has_write_fixed,
    libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with U64.ssz_write_fixed.bytes_spec x.epoch a1 (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 8 := by rw [slice_len_of_bytes hc1]; simp [uintBytes_size]
  step with U64.ssz_write_fixed.bytes_spec x.validator_index r1 (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 8 := by rw [slice_len_of_bytes hc2]; simp [uintBytes_size]
  have e1 := hback1 c1 c2 (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, hc2, veEnc]

/-- **Encode of `VoluntaryExit` ≡ EthLib.** -/
theorem VoluntaryExit.encode.agrees (x : libssz_types.verif_example.VoluntaryExit)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 16 ≤ Usize.max) :
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container veNames veFields) (veV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [VoluntaryExit.has_write_fixed, VoluntaryExit.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (veEnc x) 16#usize buf (veEnc_size x)
    (fun out ho => VoluntaryExit.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, VoluntaryExit.ethlib_encode x, hb'⟩

/-! ### `SignedVoluntaryExit` -/

/-- What libssz writes for a `SignedVoluntaryExit`: the exit, then the signature, 112 bytes. -/
def sveEnc (x : libssz_types.verif_example.SignedVoluntaryExit) : Bytes :=
  veEnc x.message ++ bytes x.signature.val

/-- A `SignedVoluntaryExit` takes 112 bytes. -/
theorem sveEnc_size (x : libssz_types.verif_example.SignedVoluntaryExit) :
    (sveEnc x).size = 112 := by
  simp [sveEnc, veEnc_size]

/-- EthLib encodes a `SignedVoluntaryExit` as `sveEnc`. -/
theorem SignedVoluntaryExit.ethlib_encode (x : libssz_types.verif_example.SignedVoluntaryExit) :
    serialize (.container sveNames sveFields) (sveV x) = .ok (sveEnc x) := by
  have hc : sveEnc x = concatParts [veEnc x.message, bytes x.signature.val] := by
    simp [sveEnc, concatParts]
  rw [sveV, sveFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, VoluntaryExit.ethlib_encode x.message, ex_ok_bind,
      serializeFields_cons, ArrayU8N.ser' 96 96#usize rfl (by decide) x.signature, ex_ok_bind,
      serializeFields_nil]
    rfl
  · rw [← hc, sveEnc_size]; omega

/-- A `SignedVoluntaryExit` is fixed-size. -/
theorem SignedVoluntaryExit.is_fixed_size :
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true := by
  simp [libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.is_fixed_size,
    VoluntaryExit.is_fixed_size, libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size]

/-- A `SignedVoluntaryExit` is written in place. -/
theorem SignedVoluntaryExit.has_write_fixed :
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    VoluntaryExit.has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

/-- A `SignedVoluntaryExit` takes 112 bytes. -/
theorem SignedVoluntaryExit.fixed_size :
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 112#usize := by
  simp only [libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.fixed_size,
    SignedVoluntaryExit.is_fixed_size, VoluntaryExit.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of `SignedVoluntaryExit` overwrites a 112-byte segment with `sveEnc x`. -/
theorem SignedVoluntaryExit.ssz_write_fixed.bytes_spec
    (x : libssz_types.verif_example.SignedVoluntaryExit) (out : Slice Std.U8)
    (h : out.length = 112) :
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_write_fixed
      x out ⦃ out' => bytes out'.val = sveEnc x ⦄ := by
  unfold
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [SignedVoluntaryExit.has_write_fixed, VoluntaryExit.fixed_size, bind_ok,
    ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with VoluntaryExit.ssz_write_fixed.bytes_spec x.message a1 (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 16 := by rw [slice_len_of_bytes hc1, veEnc_size]
  step with ArrayU8N.wr 96#usize (by simp) x.signature r1 (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 96 := by rw [slice_len_of_bytes hc2]; simp
  have e1 := hback1 c1 c2 (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, hc2, sveEnc]

/-- **Encode of `SignedVoluntaryExit` ≡ EthLib.** -/
theorem SignedVoluntaryExit.encode.agrees (x : libssz_types.verif_example.SignedVoluntaryExit)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 112 ≤ Usize.max) :
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container sveNames sveFields) (sveV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [SignedVoluntaryExit.has_write_fixed, SignedVoluntaryExit.fixed_size, bind_ok,
    ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (sveEnc x) 112#usize buf (sveEnc_size x)
    (fun out ho => SignedVoluntaryExit.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, SignedVoluntaryExit.ethlib_encode x, hb'⟩

/-! ### `SignedBeaconBlockHeader` -/

/-- What libssz writes for a `SignedBeaconBlockHeader`: the header, then the signature, 208
bytes. -/
def sbhEnc (x : libssz_types.verif_example.SignedBeaconBlockHeader) : Bytes :=
  bbhEnc (bbhC x.message) ++ bytes x.signature.val

open libssz_types.verif_example in
open libssz_types.libssz_merkle.verif_example in
/-- A `SignedBeaconBlockHeader` takes 208 bytes. -/
theorem sbhEnc_size (x : libssz_types.verif_example.SignedBeaconBlockHeader) :
    (sbhEnc x).size = 208 := by
  simp [sbhEnc, bbhEnc_size]

/-- EthLib encodes a `SignedBeaconBlockHeader` as `sbhEnc`. -/
theorem SignedBeaconBlockHeader.ethlib_encode
    (x : libssz_types.verif_example.SignedBeaconBlockHeader) :
    serialize (.container sbhNames sbhFields) (sbhV x) = .ok (sbhEnc x) := by
  have hc : sbhEnc x = concatParts [bbhEnc (bbhC x.message), bytes x.signature.val] := by
    simp [sbhEnc, concatParts]
  rw [sbhV, sbhFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, show bbhV x.message = bbhToV (bbhC x.message) from rfl,
      BeaconBlockHeader.ethlib_encode (bbhC x.message), ex_ok_bind,
      serializeFields_cons, ArrayU8N.ser' 96 96#usize rfl (by decide) x.signature, ex_ok_bind,
      serializeFields_nil]
    rfl
  · rw [← hc, sbhEnc_size]; omega

open libssz_types.verif_example in
open libssz_types.libssz_merkle.verif_example in
/-- A `SignedBeaconBlockHeader` is fixed-size. -/
theorem SignedBeaconBlockHeader.is_fixed_size :
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true := by
  simp [
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.is_fixed_size,
    BeaconBlockHeader.Insts.LibsszEncodeSszEncode.is_fixed_size,
    mBBH.is_fixed_size, libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size]

open libssz_types.verif_example in
open libssz_types.libssz_merkle.verif_example in
/-- A `SignedBeaconBlockHeader` is written in place. -/
theorem SignedBeaconBlockHeader.has_write_fixed :
    SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [
    SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    mBBH.has_write_fixed, libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

open libssz_types.verif_example in
open libssz_types.libssz_merkle.verif_example in
/-- A `SignedBeaconBlockHeader` takes 208 bytes. -/
theorem SignedBeaconBlockHeader.fixed_size :
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 208#usize := by
  simp only [
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.fixed_size,
    SignedBeaconBlockHeader.is_fixed_size,
    BeaconBlockHeader.Insts.LibsszEncodeSszEncode.fixed_size,
    mBBH.fixed_size, libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

open libssz_types.verif_example in
open libssz_types.libssz_merkle.verif_example in
/-- `ssz_write_fixed` of `SignedBeaconBlockHeader` overwrites a 208-byte segment with
`sbhEnc x`. -/
theorem SignedBeaconBlockHeader.ssz_write_fixed.bytes_spec
    (x : libssz_types.verif_example.SignedBeaconBlockHeader) (out : Slice Std.U8)
    (h : out.length = 208) :
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed
      x out ⦃ out' => bytes out'.val = sbhEnc x ⦄ := by
  unfold
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [SignedBeaconBlockHeader.has_write_fixed,
    BeaconBlockHeader.Insts.LibsszEncodeSszEncode.fixed_size,
    BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_write_fixed,
    mBBH.fixed_size, bind_ok, ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with mBBH.ssz_write_fixed.bytes_spec x.message a1 (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 112 := by rw [slice_len_of_bytes hc1, bbhEnc_size]
  step with ArrayU8N.wr 96#usize (by simp) x.signature r1 (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 96 := by rw [slice_len_of_bytes hc2]; simp
  have e1 := hback1 c1 c2 (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, hc2, sbhEnc]

/-- **Encode of `SignedBeaconBlockHeader` ≡ EthLib.** -/
theorem SignedBeaconBlockHeader.encode.agrees
    (x : libssz_types.verif_example.SignedBeaconBlockHeader)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 208 ≤ Usize.max) :
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_append
      x buf ⦃ buf' => ∃ enc, serialize (.container sbhNames sbhFields) (sbhV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [SignedBeaconBlockHeader.has_write_fixed, SignedBeaconBlockHeader.fixed_size,
    bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (sbhEnc x) 208#usize buf (sbhEnc_size x)
    (fun out ho => SignedBeaconBlockHeader.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, SignedBeaconBlockHeader.ethlib_encode x, hb'⟩

/-! ### `ProposerSlashing` -/

/-- What libssz writes for a `ProposerSlashing`: the two signed headers, 416 bytes. -/
def psEnc (x : libssz_types.verif_example.ProposerSlashing) : Bytes :=
  sbhEnc x.signed_header_1 ++ sbhEnc x.signed_header_2

/-- A `ProposerSlashing` takes 416 bytes. -/
theorem psEnc_size (x : libssz_types.verif_example.ProposerSlashing) : (psEnc x).size = 416 := by
  simp [psEnc, sbhEnc_size]

/-- EthLib encodes a `ProposerSlashing` as `psEnc`. -/
theorem ProposerSlashing.ethlib_encode (x : libssz_types.verif_example.ProposerSlashing) :
    serialize (.container psNames psFields) (psV x) = .ok (psEnc x) := by
  have hc : psEnc x = concatParts [sbhEnc x.signed_header_1, sbhEnc x.signed_header_2] := by
    simp [psEnc, concatParts]
  rw [psV, psFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, SignedBeaconBlockHeader.ethlib_encode x.signed_header_1,
      ex_ok_bind, serializeFields_cons, SignedBeaconBlockHeader.ethlib_encode x.signed_header_2,
      ex_ok_bind, serializeFields_nil]
    rfl
  · rw [← hc, psEnc_size]; omega

/-- A `ProposerSlashing` is fixed-size. -/
theorem ProposerSlashing.is_fixed_size :
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true := by
  simp [libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.is_fixed_size,
    SignedBeaconBlockHeader.is_fixed_size]

/-- A `ProposerSlashing` is written in place. -/
theorem ProposerSlashing.has_write_fixed :
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    SignedBeaconBlockHeader.has_write_fixed]

/-- A `ProposerSlashing` takes 416 bytes. -/
theorem ProposerSlashing.fixed_size :
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 416#usize := by
  simp only [libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.fixed_size,
    ProposerSlashing.is_fixed_size, SignedBeaconBlockHeader.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of `ProposerSlashing` overwrites a 416-byte segment with `psEnc x`. -/
theorem ProposerSlashing.ssz_write_fixed.bytes_spec
    (x : libssz_types.verif_example.ProposerSlashing) (out : Slice Std.U8)
    (h : out.length = 416) :
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = psEnc x ⦄ := by
  unfold libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [ProposerSlashing.has_write_fixed, SignedBeaconBlockHeader.fixed_size, bind_ok,
    ↓reduceIte]
  have hpre : (208#usize).val ≤ out.length := by rw [h]; decide
  step with core.slice.Slice.split_at_mut.spec out 208#usize hpre
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with SignedBeaconBlockHeader.ssz_write_fixed.bytes_spec x.signed_header_1 a1
    (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 208 := by rw [slice_len_of_bytes hc1, sbhEnc_size]
  step with SignedBeaconBlockHeader.ssz_write_fixed.bytes_spec x.signed_header_2 r1
    (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 208 := by rw [slice_len_of_bytes hc2, sbhEnc_size]
  have e1 := hback1 c1 c2 (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, hc2, psEnc]

/-- **Encode of `ProposerSlashing` ≡ EthLib.** -/
theorem ProposerSlashing.encode.agrees (x : libssz_types.verif_example.ProposerSlashing)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 416 ≤ Usize.max) :
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container psNames psFields) (psV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [ProposerSlashing.has_write_fixed, ProposerSlashing.fixed_size, bind_ok, ↓reduceIte]
  apply WP.spec_mono (append_via_write_fixed _ x (psEnc x) 416#usize buf (psEnc_size x)
    (fun out ho => ProposerSlashing.ssz_write_fixed.bytes_spec x out ho) h)
  intro b' hb'
  exact ⟨_, ProposerSlashing.ethlib_encode x, hb'⟩

/-! ## Slices of the containers -/

open libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of the tree's `Checkpoint`**: the 40-byte encodings of the
items, one after the other. -/
theorem MerkleCheckpoint.ssz_append_fixed_slice.spec
    (items : Slice libssz_merkle.verif_example.Checkpoint) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 40 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => cpEnc (cpC x)) ⦄ :=
  derived_append_fixed_slice.spec _ (fun x => cpEnc (cpC x)) 40#usize
    (fun x => cpEnc_size (cpC x))
    (fun x out ho => mCheckpoint.ssz_write_fixed.bytes_spec x out ho) _ _
    mCheckpoint.fixed_size mCheckpoint.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of the tree's `Fork`**: the 16-byte encodings of the
items, one after the other. -/
theorem MerkleFork.ssz_append_fixed_slice.spec
    (items : Slice libssz_merkle.verif_example.Fork) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 16 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++
        concatParts (items.val.map fun x => forkEnc (forkC x)) ⦄ :=
  derived_append_fixed_slice.spec _ (fun x => forkEnc (forkC x)) 16#usize
    (fun x => forkEnc_size (forkC x))
    (fun x out ho => mFork.ssz_write_fixed.bytes_spec x out ho) _ _
    mFork.fixed_size mFork.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of the tree's `BeaconBlockHeader`**: the 112-byte encodings of the
items, one after the other. -/
theorem MerkleBeaconBlockHeader.ssz_append_fixed_slice.spec
    (items : Slice libssz_merkle.verif_example.BeaconBlockHeader) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 112 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => bbhEnc (bbhC x)) ⦄ :=
  derived_append_fixed_slice.spec _ (fun x => bbhEnc (bbhC x)) 112#usize
    (fun x => bbhEnc_size (bbhC x))
    (fun x out ho => mBBH.ssz_write_fixed.bytes_spec x out ho) _ _
    mBBH.fixed_size mBBH.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of the tree's `Validator`**: the 121-byte encodings of the
items, one after the other. -/
theorem MerkleValidator.ssz_append_fixed_slice.spec
    (items : Slice libssz_merkle.verif_example.Validator) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 121 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => valEnc (valC x)) ⦄ :=
  derived_append_fixed_slice.spec _ (fun x => valEnc (valC x)) 121#usize
    (fun x => valEnc_size (valC x))
    (fun x out ho => mValidator.ssz_write_fixed.bytes_spec x out ho) _ _
    mValidator.fixed_size mValidator.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of `Eth1Data`**: the 72-byte encodings of the
items, one after the other. -/
theorem Eth1Data.ssz_append_fixed_slice.spec
    (items : Slice libssz_types.verif_example.Eth1Data) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 72 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => ethEnc x) ⦄ :=
  derived_append_fixed_slice.spec _ ethEnc 72#usize
    ethEnc_size
    (fun x out ho => Eth1Data.ssz_write_fixed.bytes_spec x out ho) _ _
    Eth1Data.fixed_size Eth1Data.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of `VoluntaryExit`**: the 16-byte encodings of the
items, one after the other. -/
theorem VoluntaryExit.ssz_append_fixed_slice.spec
    (items : Slice libssz_types.verif_example.VoluntaryExit) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 16 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => veEnc x) ⦄ :=
  derived_append_fixed_slice.spec _ veEnc 16#usize
    veEnc_size
    (fun x out ho => VoluntaryExit.ssz_write_fixed.bytes_spec x out ho) _ _
    VoluntaryExit.fixed_size VoluntaryExit.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of `SignedVoluntaryExit`**: the 112-byte encodings of the
items, one after the other. -/
theorem SignedVoluntaryExit.ssz_append_fixed_slice.spec
    (items : Slice libssz_types.verif_example.SignedVoluntaryExit) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 112 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => sveEnc x) ⦄ :=
  derived_append_fixed_slice.spec _ sveEnc 112#usize
    sveEnc_size
    (fun x out ho => SignedVoluntaryExit.ssz_write_fixed.bytes_spec x out ho) _ _
    SignedVoluntaryExit.fixed_size SignedVoluntaryExit.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of `SignedBeaconBlockHeader`**: the 208-byte encodings of the
items, one after the other. -/
theorem SignedBeaconBlockHeader.ssz_append_fixed_slice.spec
    (items : Slice libssz_types.verif_example.SignedBeaconBlockHeader) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 208 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => sbhEnc x) ⦄ :=
  derived_append_fixed_slice.spec _ sbhEnc 208#usize
    sbhEnc_size
    (fun x out ho => SignedBeaconBlockHeader.ssz_write_fixed.bytes_spec x out ho) _ _
    SignedBeaconBlockHeader.fixed_size SignedBeaconBlockHeader.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of `ProposerSlashing`**: the 416-byte encodings of the
items, one after the other. -/
theorem ProposerSlashing.ssz_append_fixed_slice.spec
    (items : Slice libssz_types.verif_example.ProposerSlashing) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 416 * items.length ≤ Usize.max) :
    ssz_append_fixed_slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => psEnc x) ⦄ :=
  derived_append_fixed_slice.spec _ psEnc 416#usize
    psEnc_size
    (fun x out ho => ProposerSlashing.ssz_write_fixed.bytes_spec x out ho) _ _
    ProposerSlashing.fixed_size ProposerSlashing.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

/-! ## `SszList`, `SszVector` and `ProgressiveList` of the containers -/

/-- `SszList<Checkpoint, N>::ssz_append`
(the tree's `Checkpoint`) appends the EthLib encoding of a list
within its limit. -/
theorem SszListMerkleCheckpoint.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.Checkpoint N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 40 * l.length < 2 ^ 32)
    (hb : buf.length + 40 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container cpNames cpFields) N.val)
          (.seq (l.val.map cpV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    (fun x => cpEnc (cpC x))
    (.container cpNames cpFields) cpV
    40 rfl mCheckpoint.is_fixed_size (fun x => cpEnc_size (cpC x))
    (fun s b hb => MerkleCheckpoint.ssz_append_fixed_slice.spec s b hb)
    (fun x => Checkpoint.ethlib_encode (cpC x)) l buf hl hsz hb

/-- `SszVector<Checkpoint, N>::ssz_append`
(the tree's `Checkpoint`) appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorMerkleCheckpoint.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.Checkpoint N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 40 * v.length < 2 ^ 32)
    (hb : buf.length + 40 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container cpNames cpFields) N.val)
          (.seq (v.val.map cpV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    (fun x => cpEnc (cpC x))
    (.container cpNames cpFields) cpV
    40 rfl mCheckpoint.is_fixed_size (fun x => cpEnc_size (cpC x))
    (fun s b hb => MerkleCheckpoint.ssz_append_fixed_slice.spec s b hb)
    (fun x => Checkpoint.ethlib_encode (cpC x)) v buf hl hsz hb

/-- `ProgressiveList<Checkpoint>::ssz_append`
(the tree's `Checkpoint`) appends the EthLib encoding. -/
theorem ProgressiveListMerkleCheckpoint.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_merkle.verif_example.Checkpoint)
    (buf : alloc.vec.Vec Std.U8) (hsz : 40 * l.length < 2 ^ 32)
    (hb : buf.length + 40 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container cpNames cpFields) none)
          (.seq (l.val.map cpV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    (fun x => cpEnc (cpC x))
    (.container cpNames cpFields) cpV
    40 rfl mCheckpoint.is_fixed_size (fun x => cpEnc_size (cpC x))
    (fun s b hb => MerkleCheckpoint.ssz_append_fixed_slice.spec s b hb)
    (fun x => Checkpoint.ethlib_encode (cpC x)) l buf hsz hb

/-- `SszList<Fork, N>::ssz_append`
(the tree's `Fork`) appends the EthLib encoding of a list
within its limit. -/
theorem SszListMerkleFork.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.Fork N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container forkNames forkFields) N.val)
          (.seq (l.val.map forkV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode
    (fun x => forkEnc (forkC x))
    (.container forkNames forkFields) forkV
    16 rfl mFork.is_fixed_size (fun x => forkEnc_size (forkC x))
    (fun s b hb => MerkleFork.ssz_append_fixed_slice.spec s b hb)
    (fun x => Fork.ethlib_encode (forkC x)) l buf hl hsz hb

/-- `SszVector<Fork, N>::ssz_append`
(the tree's `Fork`) appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorMerkleFork.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.Fork N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 16 * v.length < 2 ^ 32)
    (hb : buf.length + 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container forkNames forkFields) N.val)
          (.seq (v.val.map forkV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode
    (fun x => forkEnc (forkC x))
    (.container forkNames forkFields) forkV
    16 rfl mFork.is_fixed_size (fun x => forkEnc_size (forkC x))
    (fun s b hb => MerkleFork.ssz_append_fixed_slice.spec s b hb)
    (fun x => Fork.ethlib_encode (forkC x)) v buf hl hsz hb

/-- `ProgressiveList<Fork>::ssz_append`
(the tree's `Fork`) appends the EthLib encoding. -/
theorem ProgressiveListMerkleFork.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_merkle.verif_example.Fork)
    (buf : alloc.vec.Vec Std.U8) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container forkNames forkFields) none)
          (.seq (l.val.map forkV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode
    (fun x => forkEnc (forkC x))
    (.container forkNames forkFields) forkV
    16 rfl mFork.is_fixed_size (fun x => forkEnc_size (forkC x))
    (fun s b hb => MerkleFork.ssz_append_fixed_slice.spec s b hb)
    (fun x => Fork.ethlib_encode (forkC x)) l buf hsz hb

/-- `SszList<BeaconBlockHeader, N>::ssz_append`
(the tree's `BeaconBlockHeader`) appends the EthLib encoding of a list
within its limit. -/
theorem SszListMerkleBeaconBlockHeader.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.BeaconBlockHeader N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 112 * l.length < 2 ^ 32)
    (hb : buf.length + 112 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container bbhNames bbhFields) N.val)
          (.seq (l.val.map bbhV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    (fun x => bbhEnc (bbhC x))
    (.container bbhNames bbhFields) bbhV
    112 rfl mBBH.is_fixed_size (fun x => bbhEnc_size (bbhC x))
    (fun s b hb => MerkleBeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    (fun x => BeaconBlockHeader.ethlib_encode (bbhC x)) l buf hl hsz hb

/-- `SszVector<BeaconBlockHeader, N>::ssz_append`
(the tree's `BeaconBlockHeader`) appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorMerkleBeaconBlockHeader.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.BeaconBlockHeader N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 112 * v.length < 2 ^ 32)
    (hb : buf.length + 112 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container bbhNames bbhFields) N.val)
          (.seq (v.val.map bbhV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    (fun x => bbhEnc (bbhC x))
    (.container bbhNames bbhFields) bbhV
    112 rfl mBBH.is_fixed_size (fun x => bbhEnc_size (bbhC x))
    (fun s b hb => MerkleBeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    (fun x => BeaconBlockHeader.ethlib_encode (bbhC x)) v buf hl hsz hb

/-- `ProgressiveList<BeaconBlockHeader>::ssz_append`
(the tree's `BeaconBlockHeader`) appends the EthLib encoding. -/
theorem ProgressiveListMerkleBeaconBlockHeader.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_merkle.verif_example.BeaconBlockHeader)
    (buf : alloc.vec.Vec Std.U8) (hsz : 112 * l.length < 2 ^ 32)
    (hb : buf.length + 112 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container bbhNames bbhFields) none)
          (.seq (l.val.map bbhV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    (fun x => bbhEnc (bbhC x))
    (.container bbhNames bbhFields) bbhV
    112 rfl mBBH.is_fixed_size (fun x => bbhEnc_size (bbhC x))
    (fun s b hb => MerkleBeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    (fun x => BeaconBlockHeader.ethlib_encode (bbhC x)) l buf hsz hb

/-- `SszList<Validator, N>::ssz_append`
(the tree's `Validator`) appends the EthLib encoding of a list
within its limit. -/
theorem SszListMerkleValidator.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.Validator N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 121 * l.length < 2 ^ 32)
    (hb : buf.length + 121 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container valNames valFields) N.val)
          (.seq (l.val.map valV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode
    (fun x => valEnc (valC x))
    (.container valNames valFields) valV
    121 rfl mValidator.is_fixed_size (fun x => valEnc_size (valC x))
    (fun s b hb => MerkleValidator.ssz_append_fixed_slice.spec s b hb)
    (fun x => Validator.ethlib_encode (valC x)) l buf hl hsz hb

/-- `SszVector<Validator, N>::ssz_append`
(the tree's `Validator`) appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorMerkleValidator.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.Validator N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 121 * v.length < 2 ^ 32)
    (hb : buf.length + 121 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container valNames valFields) N.val)
          (.seq (v.val.map valV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode
    (fun x => valEnc (valC x))
    (.container valNames valFields) valV
    121 rfl mValidator.is_fixed_size (fun x => valEnc_size (valC x))
    (fun s b hb => MerkleValidator.ssz_append_fixed_slice.spec s b hb)
    (fun x => Validator.ethlib_encode (valC x)) v buf hl hsz hb

/-- `ProgressiveList<Validator>::ssz_append`
(the tree's `Validator`) appends the EthLib encoding. -/
theorem ProgressiveListMerkleValidator.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_merkle.verif_example.Validator)
    (buf : alloc.vec.Vec Std.U8) (hsz : 121 * l.length < 2 ^ 32)
    (hb : buf.length + 121 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container valNames valFields) none)
          (.seq (l.val.map valV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode
    (fun x => valEnc (valC x))
    (.container valNames valFields) valV
    121 rfl mValidator.is_fixed_size (fun x => valEnc_size (valC x))
    (fun s b hb => MerkleValidator.ssz_append_fixed_slice.spec s b hb)
    (fun x => Validator.ethlib_encode (valC x)) l buf hsz hb

/-- `SszList<Eth1Data, N>::ssz_append` appends the EthLib encoding of a list
within its limit. -/
theorem SszListEth1Data.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Eth1Data N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 72 * l.length < 2 ^ 32)
    (hb : buf.length + 72 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container ethNames ethFields) N.val)
          (.seq (l.val.map ethV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode
    ethEnc
    (.container ethNames ethFields) ethV
    72 rfl Eth1Data.is_fixed_size ethEnc_size
    (fun s b hb => Eth1Data.ssz_append_fixed_slice.spec s b hb)
    Eth1Data.ethlib_encode l buf hl hsz hb

/-- `SszVector<Eth1Data, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEth1Data.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.Eth1Data N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 72 * v.length < 2 ^ 32)
    (hb : buf.length + 72 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container ethNames ethFields) N.val)
          (.seq (v.val.map ethV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode
    ethEnc
    (.container ethNames ethFields) ethV
    72 rfl Eth1Data.is_fixed_size ethEnc_size
    (fun s b hb => Eth1Data.ssz_append_fixed_slice.spec s b hb)
    Eth1Data.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<Eth1Data>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEth1Data.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_types.verif_example.Eth1Data)
    (buf : alloc.vec.Vec Std.U8) (hsz : 72 * l.length < 2 ^ 32)
    (hb : buf.length + 72 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container ethNames ethFields) none)
          (.seq (l.val.map ethV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode
    ethEnc
    (.container ethNames ethFields) ethV
    72 rfl Eth1Data.is_fixed_size ethEnc_size
    (fun s b hb => Eth1Data.ssz_append_fixed_slice.spec s b hb)
    Eth1Data.ethlib_encode l buf hsz hb

/-- `SszList<VoluntaryExit, N>::ssz_append` appends the EthLib encoding of a list
within its limit. -/
theorem SszListVoluntaryExit.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.VoluntaryExit N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container veNames veFields) N.val)
          (.seq (l.val.map veV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode
    veEnc
    (.container veNames veFields) veV
    16 rfl VoluntaryExit.is_fixed_size veEnc_size
    (fun s b hb => VoluntaryExit.ssz_append_fixed_slice.spec s b hb)
    VoluntaryExit.ethlib_encode l buf hl hsz hb

/-- `SszVector<VoluntaryExit, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorVoluntaryExit.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.VoluntaryExit N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 16 * v.length < 2 ^ 32)
    (hb : buf.length + 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container veNames veFields) N.val)
          (.seq (v.val.map veV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode
    veEnc
    (.container veNames veFields) veV
    16 rfl VoluntaryExit.is_fixed_size veEnc_size
    (fun s b hb => VoluntaryExit.ssz_append_fixed_slice.spec s b hb)
    VoluntaryExit.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<VoluntaryExit>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListVoluntaryExit.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_types.verif_example.VoluntaryExit)
    (buf : alloc.vec.Vec Std.U8) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container veNames veFields) none)
          (.seq (l.val.map veV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode
    veEnc
    (.container veNames veFields) veV
    16 rfl VoluntaryExit.is_fixed_size veEnc_size
    (fun s b hb => VoluntaryExit.ssz_append_fixed_slice.spec s b hb)
    VoluntaryExit.ethlib_encode l buf hsz hb

/-- `SszList<SignedVoluntaryExit, N>::ssz_append` appends the EthLib encoding of a list
within its limit. -/
theorem SszListSignedVoluntaryExit.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.SignedVoluntaryExit N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 112 * l.length < 2 ^ 32)
    (hb : buf.length + 112 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container sveNames sveFields) N.val)
          (.seq (l.val.map sveV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode
    sveEnc
    (.container sveNames sveFields) sveV
    112 rfl SignedVoluntaryExit.is_fixed_size sveEnc_size
    (fun s b hb => SignedVoluntaryExit.ssz_append_fixed_slice.spec s b hb)
    SignedVoluntaryExit.ethlib_encode l buf hl hsz hb

/-- `SszVector<SignedVoluntaryExit, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorSignedVoluntaryExit.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.SignedVoluntaryExit N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 112 * v.length < 2 ^ 32)
    (hb : buf.length + 112 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container sveNames sveFields) N.val)
          (.seq (v.val.map sveV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode
    sveEnc
    (.container sveNames sveFields) sveV
    112 rfl SignedVoluntaryExit.is_fixed_size sveEnc_size
    (fun s b hb => SignedVoluntaryExit.ssz_append_fixed_slice.spec s b hb)
    SignedVoluntaryExit.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<SignedVoluntaryExit>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListSignedVoluntaryExit.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_types.verif_example.SignedVoluntaryExit)
    (buf : alloc.vec.Vec Std.U8) (hsz : 112 * l.length < 2 ^ 32)
    (hb : buf.length + 112 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container sveNames sveFields) none)
          (.seq (l.val.map sveV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode
    sveEnc
    (.container sveNames sveFields) sveV
    112 rfl SignedVoluntaryExit.is_fixed_size sveEnc_size
    (fun s b hb => SignedVoluntaryExit.ssz_append_fixed_slice.spec s b hb)
    SignedVoluntaryExit.ethlib_encode l buf hsz hb

/-- `SszList<SignedBeaconBlockHeader, N>::ssz_append` appends the EthLib encoding of a list
within its limit. -/
theorem SszListSignedBeaconBlockHeader.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.SignedBeaconBlockHeader N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 208 * l.length < 2 ^ 32)
    (hb : buf.length + 208 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container sbhNames sbhFields) N.val)
          (.seq (l.val.map sbhV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode
    sbhEnc
    (.container sbhNames sbhFields) sbhV
    208 rfl SignedBeaconBlockHeader.is_fixed_size sbhEnc_size
    (fun s b hb => SignedBeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    SignedBeaconBlockHeader.ethlib_encode l buf hl hsz hb

/-- `SszVector<SignedBeaconBlockHeader, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorSignedBeaconBlockHeader.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.SignedBeaconBlockHeader N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 208 * v.length < 2 ^ 32)
    (hb : buf.length + 208 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container sbhNames sbhFields) N.val)
          (.seq (v.val.map sbhV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode
    sbhEnc
    (.container sbhNames sbhFields) sbhV
    208 rfl SignedBeaconBlockHeader.is_fixed_size sbhEnc_size
    (fun s b hb => SignedBeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    SignedBeaconBlockHeader.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<SignedBeaconBlockHeader>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListSignedBeaconBlockHeader.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.SignedBeaconBlockHeader)
    (buf : alloc.vec.Vec Std.U8) (hsz : 208 * l.length < 2 ^ 32)
    (hb : buf.length + 208 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container sbhNames sbhFields) none)
          (.seq (l.val.map sbhV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode
    sbhEnc
    (.container sbhNames sbhFields) sbhV
    208 rfl SignedBeaconBlockHeader.is_fixed_size sbhEnc_size
    (fun s b hb => SignedBeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    SignedBeaconBlockHeader.ethlib_encode l buf hsz hb

/-- `SszList<ProposerSlashing, N>::ssz_append` appends the EthLib encoding of a list
within its limit. -/
theorem SszListProposerSlashing.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.ProposerSlashing N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 416 * l.length < 2 ^ 32)
    (hb : buf.length + 416 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.list (.container psNames psFields) N.val)
          (.seq (l.val.map psV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode
    psEnc
    (.container psNames psFields) psV
    416 rfl ProposerSlashing.is_fixed_size psEnc_size
    (fun s b hb => ProposerSlashing.ssz_append_fixed_slice.spec s b hb)
    ProposerSlashing.ethlib_encode l buf hl hsz hb

/-- `SszVector<ProposerSlashing, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorProposerSlashing.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.ProposerSlashing N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 416 * v.length < 2 ^ 32)
    (hb : buf.length + 416 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode v buf
      ⦃ buf' =>
      ∃ enc, serialize (.vector (.container psNames psFields) N.val)
          (.seq (v.val.map psV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode
    psEnc
    (.container psNames psFields) psV
    416 rfl ProposerSlashing.is_fixed_size psEnc_size
    (fun s b hb => ProposerSlashing.ssz_append_fixed_slice.spec s b hb)
    ProposerSlashing.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<ProposerSlashing>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListProposerSlashing.ssz_append.spec
    (l :
      libssz_types.progressive_list.ProgressiveList libssz_types.verif_example.ProposerSlashing)
    (buf : alloc.vec.Vec Std.U8) (hsz : 416 * l.length < 2 ^ 32)
    (hb : buf.length + 416 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode l buf
      ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container psNames psFields) none)
          (.seq (l.val.map psV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode
    psEnc
    (.container psNames psFields) psV
    416 rfl ProposerSlashing.is_fixed_size psEnc_size
    (fun s b hb => ProposerSlashing.ssz_append_fixed_slice.spec s b hb)
    ProposerSlashing.ethlib_encode l buf hsz hb

end Libssz.SszTypes
