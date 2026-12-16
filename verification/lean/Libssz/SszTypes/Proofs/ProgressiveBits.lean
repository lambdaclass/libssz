module
public import Libssz.SszTypes.Proofs.Bits
public import Libssz.SszTypes.Proofs.Progressive
import all Aeneas.Data.List.List
@[expose] public section

/-!
# `ProgressiveBitlist`

`ProgressiveBitlist` (EIP-7916) stores its bits as `SszBitlist` does, eight per byte with a bit
count, and has no limit. It encodes and decodes as a bitlist, with a delimiter bit; its root is
the progressive tree of the packed bits, with the bit count mixed in.

Its EthLib type is `ProgressiveBitList` without a limit (`.progressiveBitList none`), and its
value is `unpackBits bytes len`. The encode and root theorems require canonical bytes
(`Canon`), which decoding guarantees.

Decoding accepts every bit count that fits in a `usize`, up to and including `usize::MAX`, whose
encoding of `usize::MAX / 8 + 1` bytes fits too; EthLib has no bound. They agree while the
delimiter gives at most `usize::MAX` bits, and past that they differ
(`ProgressiveBitlist.decode_diverges`).
-/

open Aeneas Aeneas.Std Result
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz
open Libssz.Merkle

namespace Libssz.SszTypes

/-! ## EthLib: a progressive bitlist without a limit -/

/-- A progressive bitlist without a limit serializes as its delimited packing. -/
theorem serialize_progressiveBitList (bits : Array Bool) :
    serialize (.progressiveBitList none) (.bits bits) = .ok (packBitsDelimited bits) := by
  simp [serialize, boundCheck, Pure.pure, Except.pure, Bind.bind, Except.bind]

/-- A progressive bitlist without a limit deserializes as the delimited bits, with no cap. -/
theorem deserialize_progressiveBitList (D : Bytes) :
    deserialize (.progressiveBitList none) D =
      match unpackDelimited none D with
      | .ok bits => .ok (.bits bits)
      | .error e => .error e := by
  simp only [deserialize, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases unpackDelimited none D <;> rfl

/-- **The root of a progressive bitlist** according to EthLib, with the bits of canonical bytes:
the progressive tree of those bytes, and the bit count mixed in on the right. -/
theorem hashTreeRoot_progressiveBitList (B : Bytes) (n : Nat) (hc : Canon B n) :
    hashTreeRoot (.progressiveBitList none) (.bits (unpackBits B n)) =
      (lengthWord n).map
        fun word => mixIn (merkleizeProgressiveUnchecked (packBytes B).toList) word := by
  rw [hashTreeRoot_eq_nesting, show (Desc.progressiveBitList none).nesting = 1 from rfl,
    hashTreeRootAt_succ]
  have hp : packedBits (unpackBits B n) = packBytes B := by
    simp only [packedBits, unpackBits_size]; rw [hc]
  cases hword : lengthWord n with
  | error e =>
    simp [merkleLayout, boundCheck, hword, Except.map, Pure.pure, Except.pure, Bind.bind,
      Except.bind]
  | ok word =>
  have hlay : merkleLayout (.progressiveBitList none) (.bits (unpackBits B n)) =
      .ok (MerkleLayout.packing (packBytes B) none (some word)) := by
    simp [merkleLayout, hp, hword, boundCheck, Pure.pure, Except.pure, Bind.bind, Except.bind]
  simp only [hlay, Bind.bind, Except.bind]
  simp only [layoutChunksAt_eq, MerkleLayout.packing, Leaves.count, Option.getD_none,
    Array.extract_size]
  simp [Pure.pure, Except.pure, Except.map]

/-! ## `hash_tree_root` -/

section Roots

variable {H : Type} (inst : libssz_merkle.Sha256Hasher H) (h : H) (hl : Lawful inst h)

include hl in
/-- **`ProgressiveBitlist`**: the `hash_tree_root` is EthLib's for `ProgressiveBitList`, if the
bytes are canonical. -/
theorem ProgressiveBitlist.hash_tree_root.spec (x : libssz_types.progressive_bitlist.ProgressiveBitlist)
    (hc : Canon (bytes x.bytes.val) x.len.val) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      inst x h ⦃ r =>
      hashTreeRoot (.progressiveBitList none) (.bits (unpackBits (bytes x.bytes.val) x.len.val)) =
        .ok (bytes r.val) ⦄ := by
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  simp only [libssz_types.progressive_bitlist.ProgressiveBitlist.as_bytes,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    Libssz.SmallVecModel.deref, bind_ok, libssz_types.libssz_merkle.pack_bits,
    libssz_types.libssz_merkle.merkleize_progressive, libssz_types.libssz_merkle.mix_in_length]
  have hd : (alloc.vec.Vec.deref x.bytes).val = x.bytes.val := by simp [alloc.vec.Vec.deref]
  apply WP.spec_bind (pack_bits_canon _ x.len (by rw [hd]; exact hc))
  intro chunks hch
  rw [hd] at hch
  have hcd : (alloc.vec.Vec.deref chunks).val = chunks.val := by simp [alloc.vec.Vec.deref]
  step with merkleize_progressive.spec inst h hl (alloc.vec.Vec.deref chunks) (by
      have e1 : (alloc.vec.Vec.deref chunks).length = chunks.val.length := by
        simp [alloc.vec.Vec.deref]
      have h1 : (chunksOf chunks.val).size = chunks.val.length := chunksOf_size _
      have := chunks_bits_le _ x.len.val hc.size
      have : x.len.val ≤ Usize.max := by scalar_tac
      have : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge
      rw [hch] at h1
      omega)
    as ⟨ root, hroot ⟩
  step with mix_in_length.spec inst h hl root x.len as ⟨ r, word, hword, hr ⟩
  rw [hcd, hch] at hroot
  rw [hashTreeRoot_progressiveBitList _ _ hc, hr, hroot, hword]
  rfl

end Roots

/-! ## Encode and decode -/

/-- **Encode `ProgressiveBitlist`**: it appends EthLib's encoding, if the bytes are canonical.
It requires that the `len / 8 + 1` bytes of the encoding fit after `buf` in a `usize`. -/
theorem ProgressiveBitlist.ssz_append.spec (x : libssz_types.progressive_bitlist.ProgressiveBitlist)
    (buf : alloc.vec.Vec Std.U8) (hc : Canon (bytes x.bytes.val) x.len.val)
    (hsz : buf.length + (x.len.val / 8 + 1) ≤ Usize.max) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszEncodeSszEncode.ssz_append
      x buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveBitList none)
          (.bits (unpackBits (bytes x.bytes.val) x.len.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  have hser := serialize_progressiveBitList (unpackBits (bytes x.bytes.val) x.len.val)
  have hs := hc.size
  rw [Libssz.Proofs.bytes_size] at hs
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszEncodeSszEncode.ssz_append
  split
  · rename_i h0
    step with alloc.vec.Vec.push_spec buf 1#u8 (by simp [alloc.vec.Vec.length] at hsz; omega)
      as ⟨ buf', hbuf' ⟩
    refine ⟨_, hser, ?_⟩
    have h0' : x.len.val = 0 := by simp [h0]
    rw [hbuf', Libssz.Proofs.bytes_append, h0']
    have he : unpackBits (bytes x.bytes.val) 0 = #[] := by simp [unpackBits]
    rw [he]
    congr 1
  · rename_i h0
    have hL : 0 < x.len.val := by
      have : x.len ≠ 0#usize := h0
      scalar_tac
    simp only [libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszEncodeSszEncode.encoded_len,
      libssz_types.smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
      Libssz.SmallVecModel.deref, bind_ok]
    step as ⟨ q, hq ⟩
    step as ⟨ E, hE ⟩
    have hE' : E.val = (x.len.val + 8) / 8 := by
      rw [hE, hq]; omega
    step with Libssz.Proofs.extend_from_slice_u8_spec buf (alloc.vec.Vec.deref x.bytes)
      (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.length] at hsz ⊢; omega) as ⟨ buf1, hbuf1 ⟩
    step as ⟨ i, hi ⟩
    step with alloc.vec.Vec.resize_spec core.clone.CloneU8 buf1 i 0#u8 rfl as ⟨ buf2, hbuf2 ⟩
    step as ⟨ dbi, hdbi ⟩
    step as ⟨ dbit, hdbit ⟩
    step as ⟨ i1, hi1bv, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    -- What remains in `buf2`: `buf`, the bytes, and zeros up to `E` bytes.
    set Bl := x.bytes.val with hBl
    have hEB : Bl.length ≤ E.val := by rw [hs, hE']; omega
    set Y := Bl ++ List.replicate (E.val - Bl.length) 0#u8 with hY
    have hYl : Y.length = E.val := by simp [hY]; omega
    have hbl : buf.val.length = buf.len.val := by simp [alloc.vec.Vec.len]
    have hbuf2' : buf2.val = buf.val ++ Y := by
      rw [hbuf2, hbuf1, hi]
      unfold List.resize
      simp only [alloc.vec.Vec.deref, Slice.from_val, ge_iff_le, Nat.zero_le, ↓reduceIte, ← hBl]
      have hl : (buf.val ++ Bl).length ≤ buf.len.val + E.val := by
        simp [alloc.vec.Vec.len]; omega
      rw [List.take_of_length_le hl, List.append_assoc, hY]
      congr 2
      simp [alloc.vec.Vec.len]; omega
    have hdl : x.len.val / 8 < E.val := by rw [hE']; omega
    have hi2l : i2.val < buf2.length := by
      rw [show buf2.length = buf2.val.length from rfl, hbuf2', List.length_append, hYl, hi2, hdbi,
        hbl]
      omega
    step with alloc.vec.Vec.index_mut_usize_spec buf2 i2 hi2l as ⟨ i3, back, hi3, hback ⟩
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨_, hser, ?_⟩
    have hi3' : i3 = Y[x.len.val / 8]'(by omega) := by
      rw [hi3, getElem_eq_of hbuf2' _ (buf.val.length + x.len.val / 8) (by rw [hi2, hdbi, hbl])
        (by omega), List.getElem_append_right (by omega)]
      simp
    have hk : dbit.val < 8 := by rw [hdbit]; omega
    have hi1' : i1.val = 2 ^ (x.len.val % 8) := by
      rw [hi1bv, hdbit]; exact one_shl_u8 _ (by omega)
    rw [hback]
    have hset : (buf2.set i2 (i3 ||| i1)).val = buf.val ++ Y.set (x.len.val / 8) (i3 ||| i1) := by
      rw [alloc.vec.Vec.set_val_eq, hbuf2', hi2, hdbi, List.set_append_right _ _ (by omega)]
      congr 2; omega
    rw [hset, Libssz.Proofs.bytes_append]
    congr 1
    symm
    apply packBitsDelimited_eq _ _ hc
    · simp [hYl, hE']
    · intro j hj o ho
      have hjE : j < E.val := by simpa [hYl] using hj
      rw [bytes_getElem, Libssz.Proofs.byte_toNat]
      by_cases hjd : j = x.len.val / 8
      · subst hjd
        rw [List.getElem_set_self, UScalar.val_or, Nat.testBit_lor, hi1', Nat.testBit_two_pow,
          hi3', pad_get Bl _ _ (by omega)]
        congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
        omega
      · rw [List.getElem_set_ne (Ne.symm hjd), pad_get Bl _ _ (by omega)]
        have : (j * 8 + o == x.len.val) = false := by simp; omega
        rw [this, Bool.or_false]

/-- `progressive_bit_len`: the bit count if it fits in a `usize`; otherwise the error
`InvalidByteLength { expected: usize::MAX, got: usize::MAX }`. -/
private theorem progressive_bit_len.spec (len d : Std.Usize) (hlen : 0 < len.val) (hd : d.val < 8) :
    libssz_types.progressive_bitlist.progressive_bit_len len d ⦃ r =>
      match r with
      | .Ok b => b.val = 8 * (len.val - 1) + d.val
      | .Err e => Usize.max < 8 * (len.val - 1) + d.val ∧
          e = .InvalidByteLength core.num.Usize.MAX core.num.Usize.MAX ⦄ := by
  unfold libssz_types.progressive_bitlist.progressive_bit_len
  have hM : core.num.Usize.MAX.val = Usize.max := rfl
  step with bitlist.decoded_bit_len.spec len d core.num.Usize.MAX hlen hd as ⟨ r, hr ⟩
  cases r with
  | Ok b =>
    simp only [WP.spec_ok]
    exact hr.1
  | Err g =>
    simp only [WP.spec_ok]
    obtain ⟨ h1, h2 ⟩ := hr
    -- With `usize::MAX` as the bound, the count in the error cannot fit, so it is `usize::MAX`.
    have hg : g.val = Usize.max := by
      rcases h2 with h2 | ⟨ -, h2 ⟩
      · have := g.hBounds; scalar_tac
      · exact h2
    refine ⟨ by omega, ?_ ⟩
    have : g = core.num.Usize.MAX := UScalar.eq_of_val_eq (by rw [hg, hM])
    rw [this]

/-- **Decode `ProgressiveBitlist`**: the result is EthLib's for `ProgressiveBitList`, and what it
accepts has canonical bytes. It requires that a delimiter, if there is one, gives a bit count
that fits in a `usize`: past `usize::MAX` the Rust refuses the input, which EthLib accepts
(`ProgressiveBitlist.decode_diverges`). -/
theorem ProgressiveBitlist.from_ssz_bytes.spec (s : Slice Std.U8)
    (hfit : ∀ b, (bytes s.val).data.back? = some b → b ≠ 0 →
      8 * (s.length - 1) + highestBit b ≤ Usize.max) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      s ⦃ r =>
      Libssz.Proofs.Agrees
        (fun x : libssz_types.progressive_bitlist.ProgressiveBitlist =>
          .bits (unpackBits (bytes x.bytes.val) x.len.val)) r
        (deserialize (.progressiveBitList none) (bytes s.val)) ∧
      ∀ x, r = .Ok x → Canon (bytes x.bytes.val) x.len.val ⦄ := by
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  have hsz : (bytes s.val).size = s.length := by simp
  rw [deserialize_progressiveBitList]
  step as ⟨ b, hb ⟩
  split
  · rename_i hbt
    have h0 : s.length = 0 := by rw [← hb]; exact hbt
    rw [WP.spec_ok]
    have hu : unpackDelimited none (bytes s.val) = .error .emptyEncoding := by
      simp [unpackDelimited, hsz, h0, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
    rw [hu]
    exact ⟨Libssz.Proofs.ErrMatch.noDelimiter _ (Or.inl rfl), fun x hx => by cases hx⟩
  · rename_i hbf
    have hlen : 0 < s.length := by
      have : ¬ s.length = 0 := by rw [← hb]; exact hbf
      omega
    step as ⟨ i1, hi1 ⟩
    step as ⟨ last, hlast ⟩
    have hlastv : last = s.val[s.length - 1]'(by simp at hlen ⊢; omega) := by
      rw [hlast]; simp [hi1]
    have hfinal := last_byte s hlen
    rw [← hlastv] at hfinal
    have hsz0 : (bytes s.val).size ≠ 0 := by omega
    have hne : s.val ≠ [] := by intro e; simp [e] at hlen
    have hfin : (bytes s.val)[s.val.length - 1]?.getD 0 = byte last := by
      rw [← hfinal, hsz]
    split
    · rename_i hz
      rw [WP.spec_ok]
      have hz' : byte last = 0 := by rw [hz]; rfl
      refine ⟨?_, fun x hx => by cases hx⟩
      cases hall : Array.all (bytes s.val).data (fun a => a == 0) 0 s.val.length
      · have hu : unpackDelimited none (bytes s.val) = .error .trailingZeros := by
          simp [unpackDelimited, hne, hfin, hz', hall, -Libssz.Proofs.bytes_data, throw, throwThe, MonadExceptOf.throw,
            Bind.bind, Except.bind]
        rw [hu]
        exact Libssz.Proofs.ErrMatch.noDelimiter _ (Or.inr (Or.inr rfl))
      · have hu : unpackDelimited none (bytes s.val) = .error .noDelimiter := by
          simp [unpackDelimited, hne, hfin, hz', hall, -Libssz.Proofs.bytes_data, throw, throwThe, MonadExceptOf.throw,
            Bind.bind, Except.bind]
        rw [hu]
        exact Libssz.Proofs.ErrMatch.noDelimiter _ (Or.inr (Or.inl rfl))
    · rename_i hnz
      have hlnz : last.val ≠ 0 := by
        intro e; apply hnz; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
      have hl256 : last.val < 256 := by have := last.hBounds; scalar_tac
      have hk8 : Nat.log 2 last.val < 8 := log_lt_8 _ hl256
      have hlz : (core.num.U8.leading_zeros last).val = 7 - Nat.log 2 last.val := by
        have hbv : last.bv ≠ 0 := by
          intro e; apply hlnz; show last.bv.toNat = 0; rw [e]; rfl
        simp only [core.num.U8.leading_zeros, Aeneas.Std.BitVec.leadingZeros, hbv, ↓reduceIte]
        show (BitVec.ofNat 32 (8 - Nat.log 2 last.bv.toNat - 1)).toNat = _
        rw [BitVec.toNat_ofNat, show last.bv.toNat = last.val from rfl]
        omega
      simp only [lift, bind_ok]
      have hcast : (UScalar.cast UScalarTy.Usize (core.num.U8.leading_zeros last)).val =
          7 - Nat.log 2 last.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          rw [hlz]
          have : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
            simp [UScalarTy.numBits]
          have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) this
          omega), hlz]
      step as ⟨ hb, hhb ⟩
      have hhb' : hb.val = Nat.log 2 last.val := by rw [hhb, hcast]; omega
      step with progressive_bit_len.spec (Slice.len s) hb (by simp; omega)
        (by omega) as ⟨ r, hr ⟩
      rw [Slice.len_val, hhb'] at hr
      have hhB : highestBit (byte last) = Nat.log 2 last.val := by
        rw [highestBit_log _ (by intro e; apply hlnz; simpa using congrArg UInt8.toNat e),
          Libssz.Proofs.byte_toNat]
      have hbz : (byte last == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; apply hlnz; simpa using congrArg UInt8.toNat e
      cases r with
      | Ok bit_len =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hbl' := hr
        have hbl'' : bit_len.val = 8 * (s.val.length - 1) + Nat.log 2 last.val := by
          rw [hbl']
        have hu : unpackDelimited none (bytes s.val) =
            .ok (unpackBits (bytes s.val) bit_len.val) := by
          simp [unpackDelimited, hne, hfin, hbz, hhB, ← hbl'', Pure.pure,
            Except.pure]
        rw [hu]
        simp only [libssz_types.smallvec.SmallVec.from_slice,
          Libssz.SmallVecModel.from_slice,
          libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut,
          alloc.vec.Vec.index_mut_slice_index, libssz_types.smallvec.SmallVec.truncate,
          Libssz.SmallVecModel.truncate, bind_ok]
        step as ⟨ i11, hi11a, hi11b ⟩
        step as ⟨ i14, hi14 ⟩
        have hi14v : i14.val = s.val.length - 1 := by rw [hi14]; simp
        have hi14l : i14.val < ({ slice := s } : alloc.vec.Vec Std.U8).length := by
          simp [alloc.vec.Vec.length, alloc.vec.Vec.val, hi14v]; simp at hlen; omega
        step with alloc.vec.Vec.index_mut_usize_spec _ i14 hi14l as ⟨ i15, back, hi15, hback ⟩
        step as ⟨ needed, hneeded ⟩
        have hk := hk8
        have hlen' : 0 < s.val.length := by simpa using hlen
        have hi11' : i11.val = 2 ^ Nat.log 2 last.val := by
          rw [hi11a, hhb']; exact one_shl_u8 _ hk8
        have hi15' : i15 = last := by
          rw [hi15, hlastv]; simp [alloc.vec.Vec.val, hi14v, Slice.length]
        have hcv : (i15 &&& ~~~i11).val = last.val &&& (255 - 2 ^ Nat.log 2 last.val) := by
          rw [UScalar.val_and, hi15']
          show last.val &&& (~~~i11.bv).toNat = _
          rw [BitVec.toNat_not, show i11.bv.toNat = i11.val from rfl, hi11']
        have hneeded' : needed.val = (bit_len.val + 7) / 8 := by
          rw [hneeded, Nat.ceilDiv_eq_add_pred_div]; omega
        have hback' : (back (i15 &&& ~~~i11)).val = s.val.set (s.val.length - 1) (i15 &&& ~~~i11) := by
          rw [hback, alloc.vec.Vec.set_val_eq, hi14v]; rfl
        obtain ⟨ R, hR0 ⟩ : ∃ R, R = (back (i15 &&& ~~~i11)).val.take needed.val := ⟨_, rfl⟩
        set c := i15 &&& ~~~i11 with hc
        have hR : R = (s.val.set (s.val.length - 1) c).take needed.val := by rw [hR0, hback']
        have hcb : ∀ o, o < 8 → c.val.testBit o = (last.val.testBit o && (o != Nat.log 2 last.val)) := by
          intro o ho
          rw [hcv, Nat.testBit_land, clear_bit_testBit _ hk8 _ ho]
        -- Each byte of `R`, as EthLib reads it.
        have hRget : ∀ j, j < needed.val → j < s.val.length →
            ((bytes R)[j]?.getD 0).toNat = (if j = s.val.length - 1 then c else s.val[j]?.getD 0#u8).val := by
          intro j hj1 hj2
          rw [bytes_getD, hR, List.getElem?_take_of_lt hj1, List.getElem?_set]
          split
          · rename_i he; subst he; simp [hj2]
          · rename_i he; simp [Ne.symm he]
        refine ⟨?_, ?_⟩
        · show Value.bits _ = Value.bits _
          dsimp only
          simp only [alloc.vec.Vec.from_val]
          rw [← hR0]
          congr 1
          apply unpackBits_congr
          intro p hp
          have hj1 : p / 8 < needed.val := by rw [hneeded']; omega
          have hj2 : p / 8 < s.val.length := by
            rw [hbl''] at hp
            have := hk8
            have : 0 < s.val.length := by simpa using hlen
            omega
          rw [hRget _ hj1 hj2, bytes_getD]
          split
          · rename_i he
            have hpo : p % 8 < Nat.log 2 last.val := by rw [hbl''] at hp; omega
            rw [hcb _ (Nat.mod_lt _ (by norm_num)), List.getElem?_eq_getElem hj2, Option.getD_some,
              show s.val[p / 8] = last by rw [hlastv]; simp [he, Slice.length]]
            simp [show p % 8 ≠ Nat.log 2 last.val by omega]
          · rfl
        · intro x hx
          simp only [core.result.Result.Ok.injEq] at hx
          subst hx
          dsimp only
          simp only [alloc.vec.Vec.from_val]
          rw [← hR0]
          have hRs : (bytes R).size = (bit_len.val + 7) / 8 := by
            simp [hR, hneeded']; rw [hbl'']; omega
          unfold Canon
          rw [← hRs]
          apply packBits_unpackBits
          intro idx hidx o ho habove
          rw [bit_testBit _ _ ho]
          have hidx' : idx < needed.val := by rw [hRs, ← hneeded'] at hidx; exact hidx
          have hidl : idx = s.val.length - 1 := by rw [hbl''] at habove; omega
          have hidx2 : idx < s.val.length := by omega
          have := hRget idx hidx' hidx2
          have hif : (if idx = s.val.length - 1 then c else s.val[idx]?.getD 0#u8) = c := by
            split
            · rfl
            · contradiction
          rw [hif] at this
          rw [this, hcb o ho]
          have hol : Nat.log 2 last.val ≤ o := by rw [hbl''] at habove; omega
          rcases Nat.eq_or_lt_of_le hol with he | hlt
          · simp [← he]
          · rw [testBit_above_log _ _ hlt]; rfl
      | Err e =>
        exfalso
        have hbk : (bytes s.val).data.back? = some (byte last) := by
          rw [← hfin]
          simp only [Array.back?, ByteArray.size_data, hsz, ← EthLib.Base.byteArray_getElem?_eq_data]
          rw [getElem?_pos (bytes s.val) _ (by rw [hsz]; exact Nat.sub_lt hlen Nat.one_pos)]
          rfl
        have := hfit _ hbk (by intro e; apply hlnz; have := congrArg UInt8.toNat e; simpa using this)
        rw [hhB] at this
        have : s.length = s.val.length := rfl
        have := hr.1
        omega

/-- **The size of a decoded bitlist**: its encoding, `len / 8 + 1` bytes, is exactly as long as
the input. So `encoded_len` does not overflow, and `ProgressiveBitlist.ssz_append.spec` applies
to it with an empty buffer. -/
theorem ProgressiveBitlist.from_ssz_bytes.cap (s : Slice Std.U8) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      s ⦃ r => ∀ x, r = .Ok x → x.len.val / 8 + 1 = s.length ⦄ := by
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  step as ⟨ b, hb ⟩
  split
  · rw [WP.spec_ok]
    intro x hx; cases hx
  rename_i hbf
  have hlen : 0 < s.length := by
    have : ¬ s.length = 0 := by rw [← hb]; exact hbf
    omega
  step as ⟨ i1, hi1 ⟩
  step as ⟨ last, hlast ⟩
  have hlastv : last = s.val[s.length - 1]'(by simp at hlen ⊢; omega) := by
    rw [hlast]; simp [hi1]
  split
  · rw [WP.spec_ok]
    intro x hx; cases hx
  rename_i hnz
  have hlnz : last.val ≠ 0 := by
    intro e; apply hnz; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  have hl256 : last.val < 256 := by have := last.hBounds; scalar_tac
  have hk8 : Nat.log 2 last.val < 8 := log_lt_8 _ hl256
  have hlz : (core.num.U8.leading_zeros last).val = 7 - Nat.log 2 last.val := by
    have hbv : last.bv ≠ 0 := by
      intro e; apply hlnz; show last.bv.toNat = 0; rw [e]; rfl
    simp only [core.num.U8.leading_zeros, Aeneas.Std.BitVec.leadingZeros, hbv, ↓reduceIte]
    show (BitVec.ofNat 32 (8 - Nat.log 2 last.bv.toNat - 1)).toNat = _
    rw [BitVec.toNat_ofNat, show last.bv.toNat = last.val from rfl]
    omega
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast UScalarTy.Usize (core.num.U8.leading_zeros last)).val =
      7 - Nat.log 2 last.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      rw [hlz]
      have : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
        simp [UScalarTy.numBits]
      have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) this
      omega), hlz]
  step as ⟨ hb', hhb ⟩
  have hhb' : hb'.val = Nat.log 2 last.val := by rw [hhb, hcast]; omega
  step with progressive_bit_len.spec (Slice.len s) hb' (by simp; omega) (by omega) as ⟨ r, hr ⟩
  cases r with
  | Ok bit_len =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hbl : bit_len.val = 8 * (s.length - 1) + Nat.log 2 last.val := by
      rw [hr, Slice.len_val, hhb']
    simp only [libssz_types.smallvec.SmallVec.from_slice,
      Libssz.SmallVecModel.from_slice,
      libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut,
      alloc.vec.Vec.index_mut_slice_index, libssz_types.smallvec.SmallVec.truncate,
      Libssz.SmallVecModel.truncate, bind_ok]
    step as ⟨ i11, hi11a, hi11b ⟩
    step as ⟨ i14, hi14 ⟩
    have hi14v : i14.val = s.val.length - 1 := by rw [hi14]; simp
    have hi14l : i14.val < ({ slice := s } : alloc.vec.Vec Std.U8).length := by
      simp [alloc.vec.Vec.length, alloc.vec.Vec.val, hi14v]; simp at hlen; omega
    step with alloc.vec.Vec.index_mut_usize_spec _ i14 hi14l as ⟨ i15, back, hi15, hback ⟩
    step as ⟨ needed, hneeded ⟩
    intro x hx
    simp only [core.result.Result.Ok.injEq] at hx
    subst hx
    dsimp only
    omega
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    intro x hx; cases hx

/-- **Decode past `usize::MAX` bits**: when the delimiter gives a bit count that does not fit in a
`usize`, the Rust refuses the input with `InvalidByteLength { expected: usize::MAX, got:
usize::MAX }`, while EthLib, which has no bound, accepts it. -/
theorem ProgressiveBitlist.decode_diverges (s : Slice Std.U8) (b : UInt8)
    (hlast : (bytes s.val).data.back? = some b) (hb : b ≠ 0)
    (hbig : Usize.max < 8 * (s.length - 1) + highestBit b) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      s ⦃ r =>
      r = .Err (libssz_codec.error.DecodeError.InvalidByteLength core.num.Usize.MAX
        core.num.Usize.MAX) ∧
        deserialize (.progressiveBitList none) (bytes s.val) =
          .ok (.bits (unpackBits (bytes s.val) (8 * (s.length - 1) + highestBit b))) ⦄ := by
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  have hsz : (bytes s.val).size = s.length := by simp
  have hlen : 0 < s.length := by
    rw [← hsz]
    rcases Nat.eq_zero_or_pos (bytes s.val).size with h0 | h0
    · have hnil : s.val = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
      simp [Array.back?, hnil] at hlast
    · exact h0
  have hback : (bytes s.val)[s.val.length - 1]?.getD 0 = b := by
    have : (bytes s.val)[(bytes s.val).size - 1]? = some b := by
      rw [EthLib.Base.byteArray_getElem?_eq_data]; exact hlast
    rw [hsz] at this
    rw [show s.val.length = s.length from rfl, this]; rfl
  rw [deserialize_progressiveBitList]
  step as ⟨ be, hbe ⟩
  split
  · rename_i hbt
    have h0 : s.length = 0 := by rw [← hbe]; exact hbt
    omega
  step as ⟨ i1, hi1 ⟩
  step as ⟨ last, hlast' ⟩
  have hlastv : last = s.val[s.length - 1]'(by simp at hlen ⊢; omega) := by
    rw [hlast']; simp [hi1]
  have hfinal := last_byte s hlen
  rw [← hlastv] at hfinal
  have hne : s.val ≠ [] := by intro e; simp [e] at hlen
  have hfin : (bytes s.val)[s.val.length - 1]?.getD 0 = byte last := by
    rw [← hfinal, hsz]
  have hbl : byte last = b := by rw [← hfin, hback]
  split
  · rename_i hz
    exfalso; apply hb; rw [← hbl, hz]; rfl
  rename_i hnz
  have hlnz : last.val ≠ 0 := by
    intro e; apply hnz; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  have hl256 : last.val < 256 := by have := last.hBounds; scalar_tac
  have hk8 : Nat.log 2 last.val < 8 := log_lt_8 _ hl256
  have hlz : (core.num.U8.leading_zeros last).val = 7 - Nat.log 2 last.val := by
    have hbv : last.bv ≠ 0 := by
      intro e; apply hlnz; show last.bv.toNat = 0; rw [e]; rfl
    simp only [core.num.U8.leading_zeros, Aeneas.Std.BitVec.leadingZeros, hbv, ↓reduceIte]
    show (BitVec.ofNat 32 (8 - Nat.log 2 last.bv.toNat - 1)).toNat = _
    rw [BitVec.toNat_ofNat, show last.bv.toNat = last.val from rfl]
    omega
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast UScalarTy.Usize (core.num.U8.leading_zeros last)).val =
      7 - Nat.log 2 last.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      rw [hlz]
      have : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
        simp [UScalarTy.numBits]
      have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) this
      omega), hlz]
  step as ⟨ hb', hhb ⟩
  have hhb' : hb'.val = Nat.log 2 last.val := by rw [hhb, hcast]; omega
  step with progressive_bit_len.spec (Slice.len s) hb' (by simp; omega) (by omega) as ⟨ r, hr ⟩
  rw [Slice.len_val, hhb'] at hr
  have hhB : highestBit b = Nat.log 2 last.val := by
    rw [← hbl, highestBit_log _ (by intro e; apply hlnz; simpa using congrArg UInt8.toNat e),
      Libssz.Proofs.byte_toNat]
  have hbz : (b == 0) = false := by simpa using hb
  have hu : unpackDelimited none (bytes s.val) =
      .ok (unpackBits (bytes s.val) (8 * (s.length - 1) + highestBit b)) := by
    simp [unpackDelimited, hne, hback, hbz, hsz, Pure.pure, Except.pure]
  rw [hu]
  cases r with
  | Ok n =>
    exfalso
    have := n.hBounds
    rw [hhB] at hbig
    scalar_tac
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨ by rw [hr.2], trivial ⟩

end Libssz.SszTypes
