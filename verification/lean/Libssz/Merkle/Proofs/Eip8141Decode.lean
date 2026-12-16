module
public import Libssz.Merkle.Proofs.Eip8141Root
public import EthLib.Serialization.Proofs.Ssz.Codec.Loops
public import EthLib.Serialization.Proofs.Ssz.Codec.Uint
public import EthLib.Serialization.Proofs.Ssz.Codec.RoundTrip
@[expose] public section

/-!
# Canonical SSZ Decoding Proofs for EIP-8141

Proves that every extracted Rust decoder in `libssz_merkle::eip8141` is canonically
sound against `EthLib`'s SSZ serializer: whenever `decode_transaction` or
`decode_receipt` returns `Ok val`, the decoded value satisfies the length bounds
required for 40-byte Merkleization (`TransactionBounded` / `ReceiptBounded`),
`CommitmentSized`, and `EthLib.Serialization.Ssz.serialize desc (toValue val) = .ok (bytes raw.val)`.
Combined with `EthLib`'s `roundTrip_of_encoding`, this yields
`deserialize desc (bytes raw.val) = .ok (toValue val)` directly.
-/

set_option maxHeartbeats 1200000

open Aeneas Aeneas.Std Result WP
open libssz_merkle
open EthLib.Serialization.Ssz
open EthLib.Base
open Libssz.Proofs

namespace Libssz.Merkle.Eip8141

/-! ## Slice and Byte Concatenation Helpers -/

/-- `bytes` of the contiguous sub-slice `[lo, hi)` of a Rust byte slice `data`. -/
def sliceBytes (data : Slice Std.U8) (lo hi : Nat) : Bytes :=
  bytes (data.val.slice lo hi)

private theorem byte_eq_ofNat (b : Std.U8) : byte b = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have hb : b.val < 256 := by scalar_tac
  simp [byte_toNat, Nat.mod_eq_of_lt hb]

private theorem bytes_singleton (b : Std.U8) :
    bytes [b] = #[UInt8.ofNat b.val] := by
  simp [bytes, byte_eq_ofNat]

private theorem sliceBytes_size (data : Slice Std.U8) {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi ≤ data.val.length) :
    (sliceBytes data lo hi).size = hi - lo := by
  simp [sliceBytes, bytes, List.slice, List.length_take, List.length_drop]
  omega

private theorem sliceBytes_empty (data : Slice Std.U8) (k : Nat) :
    sliceBytes data k k = #[] := by
  simp [sliceBytes, bytes, List.slice]

private theorem sliceBytes_full (data : Slice Std.U8) :
    sliceBytes data 0 data.val.length = bytes data.val := by
  simp [sliceBytes, List.slice]

private theorem list_slice_append {α : Type _} (l : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    l.slice a b ++ l.slice b c = l.slice a c := by
  simp only [List.slice]
  have h1 : (l.drop a).take (c - a) = (l.drop a).take (b - a) ++ ((l.drop a).drop (b - a)).take (c - b) := by
    have hsplit : c - a = (b - a) + (c - b) := by omega
    rw [hsplit, List.take_add]
  rw [h1, List.drop_drop, show a + (b - a) = b by omega]

private theorem sliceBytes_append (data : Slice Std.U8) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    sliceBytes data a b ++ sliceBytes data b c = sliceBytes data a c := by
  simp only [sliceBytes, ← bytes_append, list_slice_append data.val hab hbc]

private theorem sliceBytes_singleton (data : Slice Std.U8) {i : Nat}
    (hi : i < data.val.length) :
    sliceBytes data i (i + 1) = #[UInt8.ofNat (data.val[i]'hi).val] := by
  have htake : (data.val.drop i).take 1 = [data.val[i]'hi] := by
    rw [List.drop_eq_getElem_cons hi]; rfl
  simp [sliceBytes, List.slice, show i + 1 - i = 1 by omega, htake, bytes, byte_eq_ofNat]

private theorem sliceBytes_drop (data : Slice Std.U8) {k : Nat} (hk : k ≤ data.val.length) :
    bytes (data.val.drop k) = sliceBytes data k data.val.length := by
  have hle : (data.val.drop k).length ≤ data.val.length - k := by simp [List.length_drop]
  simp only [sliceBytes, List.slice, List.take_of_length_le hle]

private theorem uint8_ofNat_u8 (b : Std.U8) : (UInt8.ofNat b.val).toNat = b.val := by
  have hb : b.val < 256 := by scalar_tac
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb]

private theorem bytes_getElem? (l : List Std.U8) (i : Nat) (hi : i < l.length) :
    (bytes l)[i]? = some (UInt8.ofNat (l[i]'hi).val) := by
  simp [bytes, List.getElem?_eq_getElem hi, byte_eq_ofNat]

private theorem uintBytes_1 (b : Std.U8) :
    uintBytes 1 b.val = #[UInt8.ofNat b.val] := by
  rw [uintBytes_succ, uintBytes_zero]
  have hb : b.val < 256 := by scalar_tac
  simp [Nat.mod_eq_of_lt hb]

private theorem serialize_u8 (b : Std.U8) :
    serialize (.uint 1) (.uint b.val) = .ok #[UInt8.ofNat b.val] := by
  have hb : b.val < 256 := by scalar_tac
  have hfit : uintFits 1 b.val = true := (uintFits_iff 1 b.val).mpr (by simpa using hb)
  simp [serialize, hfit, uintBytes_1]

private theorem uintBytes_eq_sliceBytes_of_readUint (data : Slice Std.U8) :
    ∀ (w off : Nat), off + w ≤ data.val.length →
      uintBytes w (readUint (bytes data.val) off w) = sliceBytes data off (off + w)
  | 0, off, _ => by
    simp [uintBytes_zero, sliceBytes_empty]
  | w + 1, off, hle => by
    rw [readUint_succ, uintBytes_succ]
    have hlt : off < data.val.length := by omega
    have hb : ((bytes data.val)[off]?.getD 0).toNat = (data.val[off]'hlt).val := by
      rw [bytes_getElem? data.val off hlt]; simp [uint8_ofNat_u8]
    have hblt : (data.val[off]'hlt).val < 256 := by scalar_tac
    rw [hb]
    have hmod : ((data.val[off]'hlt).val + 256 * readUint (bytes data.val) (off + 1) w) % 256 =
        (data.val[off]'hlt).val := by omega
    have hdiv : ((data.val[off]'hlt).val + 256 * readUint (bytes data.val) (off + 1) w) / 256 =
        readUint (bytes data.val) (off + 1) w := by omega
    rw [hmod, hdiv]
    have ih := uintBytes_eq_sliceBytes_of_readUint data w (off + 1) (by omega)
    rw [ih, ← sliceBytes_singleton data hlt]
    rw [show off + 1 + w = off + (w + 1) by omega]
    exact sliceBytes_append data (by omega) (by omega)

private theorem readUint_lt_of_slice (data : Slice Std.U8) (off w : Nat) :
    readUint (bytes data.val) off w < 2 ^ (8 * w) := by
  have h := readUint_lt_two_pow (bytes data.val) off w
  simpa [Nat.pow_mul, show (256 : Nat) = 2 ^ 8 by decide] using h

private theorem serialize_uint32_slice (a : Std.Array Std.U8 32#usize) :
    serialize (.uint 32) (uint256ToValue a) = .ok (bytes a.val) := by
  have hfit : uintFits 32 (readUint (bytes a.val) 0 32) = true :=
    (uintFits_iff 32 _).mpr (readUint_lt_two_pow _ 0 32)
  have hslice : sliceBytes a.to_slice 0 32 = bytes a.val := by
    have hlen : a.to_slice.val.length = 32 := by simp [Array.to_slice]
    have := sliceBytes_full a.to_slice
    simpa [hlen, Array.to_slice] using this
  have hbytes : uintBytes 32 (readUint (bytes a.val) 0 32) = bytes a.val := by
    have h := uintBytes_eq_sliceBytes_of_readUint a.to_slice 32 0 (by simp [Array.to_slice])
    rw [hslice] at h
    simpa [Array.to_slice] using h
  simp [serialize, uint256ToValue, hfit, hbytes]

private theorem serialize_byteVector20 (a : Std.Array Std.U8 20#usize) :
    serialize executionAddressDesc (.bytes (bytes a.val)) = .ok (bytes a.val) := by
  have hsz : (bytes a.val).size = 20 := by simp [bytes, a.property]
  simp [serialize, executionAddressDesc, bytesPerOffset, hsz, pure, Except.pure]

private theorem serialize_byteVector32 (a : Std.Array Std.U8 32#usize) :
    serialize bytes32Desc (.bytes (bytes a.val)) = .ok (bytes a.val) := by
  have hsz : (bytes a.val).size = 32 := by simp [bytes, a.property]
  simp [serialize, bytes32Desc, bytesPerOffset, hsz, pure, Except.pure]

private theorem serialize_u64 (v : Std.U64) :
    serialize (.uint 8) (.uint v.val) = .ok (uintBytes 8 v.val) := by
  have hv : v.val < 2 ^ 64 := by scalar_tac
  have hfit : uintFits 8 v.val = true := (uintFits_iff 8 v.val).mpr (by
    simpa [show (256 : Nat) ^ 8 = 2 ^ 64 by decide] using hv)
  simp [serialize, hfit]

/-! ## Low-Level Primitive Decoder Specs -/

private theorem check_ssz_len.spec (data : Slice Std.U8) :
    eip8141.check_ssz_len data ⦃ res =>
      res = .Ok () → data.val.length < 2 ^ 32 ⦄ := by
  unfold eip8141.check_ssz_len
  simp only [lift, bind_ok]
  spec_split
  · simp only [WP.spec_ok]; intro h; cases h
  · simp only [WP.spec_ok]; intro _
    rename_i hge
    have hmax : eip8141.MAX_SSZ_BYTES.val = 2 ^ 32 := by
      simp [eip8141.MAX_SSZ_BYTES]
    have hcast : (UScalar.cast .U64 (Slice.len data)).val = data.val.length := by
      simp [Slice.len]
    have hlt : (UScalar.cast .U64 (Slice.len data)).val < eip8141.MAX_SSZ_BYTES.val := by
      scalar_tac
    omega

theorem read_u32_le.spec (data : Slice Std.U8) (off : Std.Usize)
    (hle : off.val + 4 ≤ data.val.length) :
    eip8141.read_u32_le data off ⦃ v =>
      v.val = readUint (bytes data.val) off.val 4 ∧
      uintBytes 4 v.val = sliceBytes data off.val (off.val + 4) ⦄ := by
  unfold eip8141.read_u32_le
  step as ⟨ b0, hb0 ⟩
  step as ⟨ u0, hu0 ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ b1, hb1 ⟩
  step as ⟨ u1, hu1 ⟩
  step as ⟨ s1, hs1, hs1bv ⟩
  step as ⟨ i4, hi4 ⟩
  step as ⟨ b2, hb2 ⟩
  step as ⟨ u2, hu2 ⟩
  step as ⟨ s2, hs2, hs2bv ⟩
  step as ⟨ i7, hi7 ⟩
  step as ⟨ b3, hb3 ⟩
  step as ⟨ u3, hu3 ⟩
  step as ⟨ s3, hs3, hs3bv ⟩
  step as ⟨ o1, ho1, _ ⟩
  step as ⟨ o2, ho2, _ ⟩
  step as ⟨ o3, ho3, _ ⟩
  have h0 : b0.val < 256 := by scalar_tac
  have h1 : b1.val < 256 := by scalar_tac
  have h2 : b2.val < 256 := by scalar_tac
  have h3 : b3.val < 256 := by scalar_tac
  have hu0v : u0.val = b0.val := by rw [hu0]; scalar_tac
  have hu1v : u1.val = b1.val := by rw [hu1]; scalar_tac
  have hu2v : u2.val = b2.val := by rw [hu2]; scalar_tac
  have hu3v : u3.val = b3.val := by rw [hu3]; scalar_tac
  have hu32sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have hs1v : s1.val = b1.val <<< 8 := by
    rw [hs1, hu1v, Nat.shiftLeft_eq, hu32sz, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq]
  have hs2v : s2.val = b2.val <<< 16 := by
    rw [hs2, hu2v, Nat.shiftLeft_eq, hu32sz, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq]
  have hs3v : s3.val = b3.val <<< 24 := by
    rw [hs3, hu3v, Nat.shiftLeft_eq, hu32sz, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq]
  have ho3v : o3.val = b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
    have h1o : o1.val = u0.val ||| s1.val := by rw [ho1]; exact BitVec.toNat_or u0.bv s1.bv
    have h2o : o2.val = o1.val ||| s2.val := by rw [ho2]; exact BitVec.toNat_or o1.bv s2.bv
    have h3o : o3.val = o2.val ||| s3.val := by rw [ho3]; exact BitVec.toNat_or o2.bv s3.bv
    rw [h3o, h2o, h1o, hu0v, hs1v, hs2v, hs3v]
    have h12 : b0.val ||| (b1.val <<< 8) = b0.val + b1.val * 256 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h0, Nat.shiftLeft_eq]; omega
    have h123 : (b0.val + b1.val * 256) ||| (b2.val <<< 16) =
        b0.val + b1.val * 256 + b2.val * 65536 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show b0.val + b1.val * 256 < 2 ^ 16 by omega),
          Nat.shiftLeft_eq]; omega
    have h1234 : (b0.val + b1.val * 256 + b2.val * 65536) ||| (b3.val <<< 24) =
        b0.val + b1.val * 256 + b2.val * 65536 + b3.val * 16777216 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt
          (show b0.val + b1.val * 256 + b2.val * 65536 < 2 ^ 24 by omega),
          Nat.shiftLeft_eq]; omega
    rw [h12, h123, h1234]; omega
  have hval : (UScalar.cast .Usize o3).val = b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
    have hcast : (UScalar.cast .Usize o3).val = o3.val := by scalar_tac
    rw [hcast, ho3v]
  have hru : readUint (bytes data.val) off.val 4 =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
    rw [readUint_succ, readUint_succ, readUint_succ, readUint_succ, readUint_zero]
    rw [bytes_getElem? data.val off.val (by omega),
        bytes_getElem? data.val (off.val + 1) (by omega),
        bytes_getElem? data.val (off.val + 1 + 1) (by omega),
        bytes_getElem? data.val (off.val + 1 + 1 + 1) (by omega)]
    simp only [Option.getD_some, uint8_ofNat_u8]
    have h1v : i1.val = off.val + 1 := by have : (1#usize).val = 1 := rfl; omega
    have h4v : i4.val = off.val + 1 + 1 := by have : (2#usize).val = 2 := rfl; omega
    have h7v : i7.val = off.val + 1 + 1 + 1 := by have : (3#usize).val = 3 := rfl; omega
    have hq0 : data.val[off.val]? = some b0 := by rw [List.getElem?_eq_getElem (by omega), hb0]
    have hq1 : data.val[off.val + 1]? = some b1 := by rw [← h1v, List.getElem?_eq_getElem (by omega), hb1]
    have hq2 : data.val[off.val + 1 + 1]? = some b2 := by rw [← h4v, List.getElem?_eq_getElem (by omega), hb2]
    have hq3 : data.val[off.val + 1 + 1 + 1]? = some b3 := by rw [← h7v, List.getElem?_eq_getElem (by omega), hb3]
    rw [List.getElem?_eq_getElem (by omega)] at hq0 hq1 hq2 hq3
    rw [Option.some.inj hq0, Option.some.inj hq1, Option.some.inj hq2, Option.some.inj hq3]
    omega
  refine ⟨ by rw [hval, hru], ?_ ⟩
  rw [hval, ← hru]
  exact uintBytes_eq_sliceBytes_of_readUint data 4 off.val hle

private theorem read_u64_le_loop.spec (data : Slice Std.U8) (off : Std.Usize)
    (buf : Std.Array Std.U8 8#usize) (i : Std.Usize)
    (hle : off.val + 8 ≤ data.val.length) (hi : i.val ≤ 8)
    (hinv : ∀ k (hk : k < i.val), buf.val[k]'(by simp [buf.property]; omega) = data.val[off.val + k]'(by omega)) :
    eip8141.read_u64_le_loop data off buf i ⦃ out =>
      ∀ k (hk : k < 8), out.val[k]'(by simp [out.property]; omega) = data.val[off.val + k]'(by omega) ⦄ := by
  unfold eip8141.read_u64_le_loop
  spec_split
  · have hilt : i.val < 8 := by scalar_tac
    step as ⟨ idx, hidx ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ buf1, hbuf1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply read_u64_le_loop.spec data off buf1 i1 hle (by scalar_tac)
    intro k hk
    by_cases hki : k < i.val
    · have hget : buf1.val[k]'(by simp [buf1.property]; omega) = buf.val[k]'(by simp [buf.property]; omega) := by
        simp [hbuf1, Array.set]; rw [List.getElem_set_ne (by omega)]
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : buf1.val[i.val]'(by simp [buf1.property]; omega) = b := by
        simp [hbuf1, Array.set]
      rw [hget, hb]; simp [hidx]
  · simp only [WP.spec_ok]
    have hdone : i.val = 8 := by scalar_tac
    intro k hk; exact hinv k (by omega)
termination_by 8 - i.val
decreasing_by scalar_decr_tac

private theorem leValue_eq_readUint :
    ∀ (bs : List Std.U8) (off : Nat) (data : Slice Std.U8)
      (hle : off + bs.length ≤ data.val.length),
      (∀ k (hk : k < bs.length), bs[k]'hk = data.val[off + k]'(by omega)) →
      leValue UScalar.val bs = readUint (bytes data.val) off bs.length
  | [], _, _, _, _ => by simp [leValue, readUint_zero]
  | b :: rest, off, data, hle, heach => by
    have hle' : off + (rest.length + 1) ≤ data.val.length := by simpa using hle
    simp only [leValue, List.foldr_cons, List.length_cons] at *
    rw [readUint_succ]
    have h0 : b = data.val[off]'(by omega) := by simpa using heach 0 (by simp)
    have hrest : ∀ k (hk : k < rest.length), rest[k]'hk = data.val[(off + 1) + k]'(by omega) := by
      intro k hk
      have := heach (k + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    rw [bytes_getElem? data.val off (by omega)]
    simp only [Option.getD_some, uint8_ofNat_u8, ← h0]
    have ih := leValue_eq_readUint rest (off + 1) data (by omega) hrest
    simpa [leValue] using congrArg (fun x => b.val + 256 * x) ih

theorem read_u64_le.spec (data : Slice Std.U8) (off : Std.Usize)
    (hle : off.val + 8 ≤ data.val.length) :
    eip8141.read_u64_le data off ⦃ v =>
      v.val = readUint (bytes data.val) off.val 8 ∧
      serialize (.uint 8) (.uint v.val) = .ok (sliceBytes data off.val (off.val + 8)) ⦄ := by
  unfold eip8141.read_u64_le
  step with read_u64_le_loop.spec data off (Array.repeat 8#usize 0#u8) 0#usize hle (by decide)
    (fun k hk => by scalar_tac) as ⟨ buf, hbuf ⟩
  have hval : (core.num.U64.from_le_bytes buf).val = readUint (bytes data.val) off.val 8 := by
    have hspec := core.num.U64.from_le_bytes.step_spec buf
    simp only [WP.spec_ok, lift] at hspec
    have hnat : (core.num.U64.from_le_bytes buf).val = (BitVec.fromLEBytes (buf.val.map U8.bv)).toNat := by
      change (core.num.U64.from_le_bytes buf).bv.toNat = _
      rw [hspec]; rfl
    rw [hnat, toNat_fromLEBytes, leValue_map]
    have hlen : buf.val.length = 8 := by simp [buf.property]
    have hle8 : off.val + buf.val.length ≤ data.val.length := by omega
    have := leValue_eq_readUint buf.val off.val data hle8 (fun k hk => hbuf k (by omega))
    rw [hlen] at this
    simpa [Function.comp_def] using this
  refine ⟨ hval, ?_ ⟩
  rw [serialize_u64, hval, uintBytes_eq_sliceBytes_of_readUint data 8 off.val hle]

private theorem read_bytes20_loop.spec (data : Slice Std.U8) (off : Std.Usize)
    (buf : Std.Array Std.U8 20#usize) (i : Std.Usize)
    (hle : off.val + 20 ≤ data.val.length) (hi : i.val ≤ 20)
    (hinv : ∀ k (hk : k < i.val), buf.val[k]'(by simp [buf.property]; omega) = data.val[off.val + k]'(by omega)) :
    eip8141.read_bytes20_loop data off buf i ⦃ out =>
      bytes out.val = sliceBytes data off.val (off.val + 20) ⦄ := by
  unfold eip8141.read_bytes20_loop
  spec_split
  · have hilt : i.val < 20 := by scalar_tac
    step as ⟨ idx, hidx ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ buf1, hbuf1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply read_bytes20_loop.spec data off buf1 i1 hle (by scalar_tac)
    intro k hk
    by_cases hki : k < i.val
    · have hget : buf1.val[k]'(by simp [buf1.property]; omega) = buf.val[k]'(by simp [buf.property]; omega) := by
        simp [hbuf1, Array.set]; rw [List.getElem_set_ne (by omega)]
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : buf1.val[i.val]'(by simp [buf1.property]; omega) = b := by
        simp [hbuf1, Array.set]
      rw [hget, hb]; simp [hidx]
  · simp only [WP.spec_ok]
    have hdone : i.val = 20 := by scalar_tac
    have hlist : buf.val = data.val.slice off.val (off.val + 20) := by
      apply List.ext_getElem
      · simp [buf.property, List.slice, List.length_take, List.length_drop]; omega
      · intro k h1 h2
        have hk20 : k < 20 := by simp [buf.property] at h1; omega
        rw [hinv k (by omega)]
        simp [List.slice, List.getElem_take, List.getElem_drop]
    simp [sliceBytes, hlist]
termination_by 20 - i.val
decreasing_by scalar_decr_tac

theorem read_bytes20.spec (data : Slice Std.U8) (off : Std.Usize)
    (hle : off.val + 20 ≤ data.val.length) :
    eip8141.read_bytes20 data off ⦃ out =>
      bytes out.val = sliceBytes data off.val (off.val + 20) ⦄ := by
  unfold eip8141.read_bytes20
  exact read_bytes20_loop.spec data off (Array.repeat 20#usize 0#u8) 0#usize hle (by decide)
    (fun k hk => by scalar_tac)

private theorem read_bytes32_loop.spec (data : Slice Std.U8) (off : Std.Usize)
    (buf : Std.Array Std.U8 32#usize) (i : Std.Usize)
    (hle : off.val + 32 ≤ data.val.length) (hi : i.val ≤ 32)
    (hinv : ∀ k (hk : k < i.val), buf.val[k]'(by simp [buf.property]; omega) = data.val[off.val + k]'(by omega)) :
    eip8141.read_bytes32_loop data off buf i ⦃ out =>
      bytes out.val = sliceBytes data off.val (off.val + 32) ⦄ := by
  unfold eip8141.read_bytes32_loop
  spec_split
  · have hilt : i.val < 32 := by scalar_tac
    step as ⟨ idx, hidx ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ buf1, hbuf1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply read_bytes32_loop.spec data off buf1 i1 hle (by scalar_tac)
    intro k hk
    by_cases hki : k < i.val
    · have hget : buf1.val[k]'(by simp [buf1.property]; omega) = buf.val[k]'(by simp [buf.property]; omega) := by
        simp [hbuf1, Array.set]; rw [List.getElem_set_ne (by omega)]
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : buf1.val[i.val]'(by simp [buf1.property]; omega) = b := by
        simp [hbuf1, Array.set]
      rw [hget, hb]; simp [hidx]
  · simp only [WP.spec_ok]
    have hdone : i.val = 32 := by scalar_tac
    have hlist : buf.val = data.val.slice off.val (off.val + 32) := by
      apply List.ext_getElem
      · simp [buf.property, List.slice, List.length_take, List.length_drop]; omega
      · intro k h1 h2
        have hk32 : k < 32 := by simp [buf.property] at h1; omega
        rw [hinv k (by omega)]
        simp [List.slice, List.getElem_take, List.getElem_drop]
    simp [sliceBytes, hlist]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

theorem read_bytes32.spec (data : Slice Std.U8) (off : Std.Usize)
    (hle : off.val + 32 ≤ data.val.length) :
    eip8141.read_bytes32 data off ⦃ out =>
      bytes out.val = sliceBytes data off.val (off.val + 32) ⦄ := by
  unfold eip8141.read_bytes32
  exact read_bytes32_loop.spec data off (Array.repeat 32#usize 0#u8) 0#usize hle (by decide)
    (fun k hk => by scalar_tac)

private theorem copy_bytes_loop.spec (data : Slice Std.U8) (acc : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (hi : i.val ≤ data.val.length) (hacc : acc.val = data.val.take i.val) :
    eip8141.copy_bytes_loop data acc i ⦃ out => out.val = data.val ⦄ := by
  unfold eip8141.copy_bytes_loop
  dsimp only
  spec_split
  · have hilt : i.val < data.val.length := by scalar_tac
    step as ⟨ b, hb ⟩
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := data.property; rw [hacc, List.length_take]; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply copy_bytes_loop.spec data acc1 i1 (by scalar_tac)
    rw [hacc1, hacc, hi1, hb, List.take_succ_eq_append_getElem hilt]
  · simp only [WP.spec_ok]
    have hdone : i.val = data.val.length := by scalar_tac
    rw [hacc, hdone, List.take_length]
termination_by data.val.length - i.val
decreasing_by scalar_decr_tac

private theorem copy_bytes.spec (data : Slice Std.U8) :
    eip8141.copy_bytes data ⦃ out => out.val = data.val ⦄ := by
  unfold eip8141.copy_bytes
  exact copy_bytes_loop.spec data (alloc.vec.Vec.with_capacity Std.U8 (Slice.len data)) 0#usize
    (by scalar_tac) (by simp [alloc.vec.Vec.with_capacity])

/-! ## Sequence Serialization Helpers -/

private theorem headWidth_inline (parts : List Bytes) :
    headWidth (List.zipWith Prod.mk (List.replicate parts.length true) parts) =
      (parts.map _root_.Array.size).sum := by
  induction parts with
  | nil => simp [headWidth_nil]
  | cons p ps ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, headWidth_cons,
      ↓reduceIte, List.map_cons, List.sum_cons]
    omega

private theorem bodyWidth_inline (parts : List Bytes) :
    bodyWidth (List.zipWith Prod.mk (List.replicate parts.length true) parts) = 0 := by
  induction parts with
  | nil => simp [bodyWidth_nil]
  | cons p ps ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, bodyWidth_cons_inline]
    exact ih

private theorem headOf_inline_concat (start : Nat) (parts : List Bytes) :
    headOf start (List.zipWith Prod.mk (List.replicate parts.length true) parts) =
      parts.foldr (· ++ ·) #[] := by
  induction parts with
  | nil => simp [headOf_nil]
  | cons p ps ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, headOf_cons_inline,
      List.foldr_cons]
    rw [ih]

private theorem bodiesOf_inline_empty (parts : List Bytes) :
    bodiesOf (List.zipWith Prod.mk (List.replicate parts.length true) parts) = #[] := by
  induction parts with
  | nil => simp [bodiesOf_nil]
  | cons p ps ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, bodiesOf_cons_inline]
    exact ih

private theorem assemble_inline_ok (parts : List Bytes)
    (htot : (parts.map _root_.Array.size).sum < 2 ^ 32) :
    assemble (parts.map fun _ => true) parts = .ok (parts.foldr (· ++ ·) #[]) := by
  unfold assemble
  simp only [List.map_const', headWidth_inline, bodyWidth_inline, headOf_inline_concat,
    bodiesOf_inline_empty, Nat.add_zero, bytesPerOffset]
  have hnot : ¬ ((parts.map _root_.Array.size).sum ≥ 2 ^ (8 * 4)) := by omega
  simp only [hnot, ↓reduceIte, pure, Except.pure, _root_.Array.append_empty]

private theorem serialize_progressiveByteList (v : alloc.vec.Vec Std.U8)
    (hlen : v.val.length < 2 ^ 32) :
    serialize progressiveByteListDesc (byteListToValue v) = .ok (bytes v.val) := by
  unfold serialize progressiveByteListDesc byteListToValue
  simp only [boundCheck, Bind.bind, Except.bind, pure, Except.pure, serializeSequence]
  have heach : serializeEach (.uint 1) (v.val.map fun b => .uint b.val) =
      .ok (v.val.map fun b => #[UInt8.ofNat b.val]) := by
    induction v.val with
    | nil => exact serializeEach_nil _
    | cons b bs ih =>
      simp only [List.map_cons, serializeEach_cons, serialize_u8, Bind.bind, Except.bind, ih, pure, Except.pure]
  rw [heach]
  dsimp only
  have hfixed : (Desc.uint 1).isFixed = true := rfl
  simp only [hfixed]
  have hsum : ((v.val.map fun b => #[UInt8.ofNat b.val]).map _root_.Array.size).sum = v.val.length := by
    simp [List.map_map, Function.comp_def]
  rw [assemble_inline_ok _ (by omega)]
  congr 1
  induction v.val with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, bytes_cons, byte_eq_ofNat] at ih ⊢
    rw [ih]

private theorem decode_uint256_list_loop.spec (data : Slice Std.U8) (count : Std.Usize)
    (acc : alloc.vec.Vec merkle40.Uint256) (i : Std.Usize)
    (hc : count.val * 32 = data.val.length) (hi : i.val ≤ count.val)
    (hacc : acc.val.length = i.val)
    (hser : serializeEach (.uint 32) (acc.val.map uint256ToValue) =
      .ok (List.ofFn fun (k : Fin i.val) => sliceBytes data (k.val * 32) (k.val * 32 + 32))) :
    eip8141.decode_uint256_list_loop data count acc i ⦃ out =>
      out.val.length = count.val ∧
      serializeEach (.uint 32) (out.val.map uint256ToValue) =
        .ok (List.ofFn fun (k : Fin count.val) => sliceBytes data (k.val * 32) (k.val * 32 + 32)) ⦄ := by
  unfold eip8141.decode_uint256_list_loop
  spec_split
  · have hilt : i.val < count.val := by scalar_tac
    have hmul_max : i.val * 32 ≤ UScalar.max .Usize := by
      have := data.property; scalar_tac
    step as ⟨ off, hoff ⟩
    step with read_bytes32.spec data off (by omega) as ⟨ a, ha ⟩
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := data.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply decode_uint256_list_loop.spec data count acc1 i1 hc (by scalar_tac)
      (by rw [hacc1]; simp [hacc, hi1])
    have happ : ∀ (vs : List Value) (ps : List Bytes) (v : Value) (p : Bytes),
        serializeEach (.uint 32) vs = .ok ps →
        serialize (.uint 32) v = .ok p →
        serializeEach (.uint 32) (vs ++ [v]) = .ok (ps ++ [p]) := by
      intro vs
      induction vs with
      | nil =>
        intro ps v p hs hv
        simp [serializeEach_nil] at hs; subst hs
        simp [serializeEach_cons, hv, serializeEach_nil, Bind.bind, Except.bind, pure, Except.pure]
      | cons x xs ih =>
        intro ps v p hs hv
        simp only [List.cons_append, serializeEach_cons, Bind.bind, Except.bind, pure, Except.pure] at hs ⊢
        cases hx : serialize (.uint 32) x <;> rw [hx] at hs
        · cases hs
        · dsimp only at hs ⊢
          cases hxs : serializeEach (.uint 32) xs <;> rw [hxs] at hs
          · cases hs
          · simp only [Except.ok.injEq] at hs; subst hs
            rw [ih _ v p hxs hv]; rfl
    rw [hacc1, List.map_append, List.map_singleton]
    have ha_ser : serialize (.uint 32) (uint256ToValue a) = .ok (sliceBytes data (i.val * 32) (i.val * 32 + 32)) := by
      rw [serialize_uint32_slice, ha, hoff]
    rw [happ _ _ _ _ hser ha_ser]
    congr 1
    apply List.ext_getElem
    · simp [hi1]
    · intro k h1 h2
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
      by_cases hki : k < i.val
      · rw [List.getElem_append_left (by simp [hki])]; simp [hki]
      · have hkeq : k = i.val := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]; simp
  · simp only [WP.spec_ok]
    have hdone : i.val = count.val := by scalar_tac
    rw [← hdone]; exact ⟨ hacc, hser ⟩
termination_by count.val - i.val
decreasing_by scalar_decr_tac

private theorem ofFn_succ_eq_append {α : Type _} (n : Nat) (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun (k : Fin n) => f ⟨k.val, by omega⟩) ++ [f ⟨n, by omega⟩] := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn]
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simp [hkn])]; simp only [List.getElem_ofFn]
    · have hkeq : k = n := by simp at h1; omega
      subst hkeq
      rw [List.getElem_append_right (by simp)]; simp

private theorem foldr_append_ofFn_chunks (data : Slice Std.U8) (w : Nat) :
    ∀ (n : Nat), n * w ≤ data.val.length →
      (List.ofFn fun (k : Fin n) => sliceBytes data (k.val * w) (k.val * w + w)).foldr (· ++ ·) #[] =
        sliceBytes data 0 (n * w)
  | 0, _ => by simp [sliceBytes_empty]
  | n + 1, hle => by
    have hmul : (n + 1) * w = n * w + w := by ring
    have hsp := ofFn_succ_eq_append n (fun (k : Fin (n + 1)) => sliceBytes data (k.val * w) (k.val * w + w))
    rw [hsp, List.foldr_append, List.foldr_cons, List.foldr_nil, _root_.Array.append_empty]
    have hfold_append : ∀ (xs : List Bytes) (b : Bytes),
        xs.foldr (· ++ ·) b = xs.foldr (· ++ ·) #[] ++ b := by
      intro xs b
      induction xs with
      | nil => simp
      | cons x xs ih => simp [List.foldr_cons, ih, _root_.Array.append_assoc]
    dsimp only
    rw [hfold_append, foldr_append_ofFn_chunks data w n (by omega), hmul]
    exact sliceBytes_append data (Nat.zero_le (n * w)) (by omega)

private theorem sum_sizes_ofFn_chunks (data : Slice Std.U8) (w : Nat) :
    ∀ (n : Nat), n * w ≤ data.val.length →
      ((List.ofFn fun (k : Fin n) => sliceBytes data (k.val * w) (k.val * w + w)).map _root_.Array.size).sum =
        n * w
  | 0, _ => by simp
  | n + 1, hle => by
    have hmul : (n + 1) * w = n * w + w := by ring
    have hsp := ofFn_succ_eq_append n (fun (k : Fin (n + 1)) => sliceBytes data (k.val * w) (k.val * w + w))
    rw [hsp, List.map_append, List.sum_append, sum_sizes_ofFn_chunks data w n (by omega)]
    simp [sliceBytes_size data (by omega : n * w ≤ n * w + w) (by omega), hmul]

private theorem decode_uint256_list.spec (data : Slice Std.U8) :
    eip8141.decode_uint256_list data ⦃ res =>
      ∀ out, res = .Ok out →
        out.val.length * 32 = data.val.length ∧
        data.val.length < 2 ^ 32 ∧
        serialize (.progressiveList (.uint 32) none) (.seq (out.val.map uint256ToValue)) =
          .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_uint256_list
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ rem, hrem ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · step as ⟨ count, hcount ⟩
      have hc : count.val * 32 = data.val.length := by
        have hrem0 : data.val.length % 32 = 0 := by scalar_tac
        have hdiv : count.val = data.val.length / 32 := by scalar_tac
        omega
      step with decode_uint256_list_loop.spec data count
        (alloc.vec.Vec.with_capacity merkle40.Uint256 count) 0#usize hc (by scalar_tac)
        (by simp [alloc.vec.Vec.with_capacity])
        (by simp [alloc.vec.Vec.with_capacity, serializeEach_nil])
        as ⟨ out, hout_len, hser ⟩
      intro out' heq; cases heq
      refine ⟨ by omega, hlen, ?_ ⟩
      unfold serialize
      have hfixed : (Desc.uint 32).isFixed = true := rfl
      simp only [boundCheck, Bind.bind, Except.bind, serializeSequence, hser, hfixed]
      rw [assemble_inline_ok _ (by rw [sum_sizes_ofFn_chunks data 32 count.val (by omega), hc]; exact hlen)]
      rw [foldr_append_ofFn_chunks data 32 count.val (by omega), hc, sliceBytes_full]

private theorem decode_bytes32_list_loop0.spec (data : Slice Std.U8) (count : Std.Usize)
    (acc : alloc.vec.Vec (Std.Array Std.U8 32#usize)) (i : Std.Usize)
    (hc : count.val * 32 = data.val.length) (hi : i.val ≤ count.val)
    (hacc : acc.val.length = i.val)
    (hser : serializeEach bytes32Desc (acc.val.map fun b => .bytes (bytes b.val)) =
      .ok (List.ofFn fun (k : Fin i.val) => sliceBytes data (k.val * 32) (k.val * 32 + 32))) :
    eip8141.decode_bytes32_list_loop0 data count acc i ⦃ out =>
      out.val.length = count.val ∧
      serializeEach bytes32Desc (out.val.map fun b => .bytes (bytes b.val)) =
        .ok (List.ofFn fun (k : Fin count.val) => sliceBytes data (k.val * 32) (k.val * 32 + 32)) ⦄ := by
  unfold eip8141.decode_bytes32_list_loop0
  spec_split
  · have hilt : i.val < count.val := by scalar_tac
    have hmul_max : i.val * 32 ≤ UScalar.max .Usize := by
      have := data.property; scalar_tac
    step as ⟨ off, hoff ⟩
    step with read_bytes32.spec data off (by omega) as ⟨ a, ha ⟩
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := data.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply decode_bytes32_list_loop0.spec data count acc1 i1 hc (by scalar_tac)
      (by rw [hacc1]; simp [hacc, hi1])
    have happ : ∀ (vs : List Value) (ps : List Bytes) (v : Value) (p : Bytes),
        serializeEach bytes32Desc vs = .ok ps →
        serialize bytes32Desc v = .ok p →
        serializeEach bytes32Desc (vs ++ [v]) = .ok (ps ++ [p]) := by
      intro vs
      induction vs with
      | nil =>
        intro ps v p hs hv
        simp [serializeEach_nil] at hs; subst hs
        simp [serializeEach_cons, hv, serializeEach_nil, Bind.bind, Except.bind, pure, Except.pure]
      | cons x xs ih =>
        intro ps v p hs hv
        simp only [List.cons_append, serializeEach_cons, Bind.bind, Except.bind, pure, Except.pure] at hs ⊢
        cases hx : serialize bytes32Desc x <;> rw [hx] at hs
        · cases hs
        · dsimp only at hs ⊢
          cases hxs : serializeEach bytes32Desc xs <;> rw [hxs] at hs
          · cases hs
          · simp only [Except.ok.injEq] at hs; subst hs
            rw [ih _ v p hxs hv]; rfl
    rw [hacc1, List.map_append, List.map_singleton]
    have ha_ser : serialize bytes32Desc (.bytes (bytes a.val)) = .ok (sliceBytes data (i.val * 32) (i.val * 32 + 32)) := by
      rw [serialize_byteVector32, ha, hoff]
    rw [happ _ _ _ _ hser ha_ser]
    congr 1
    apply List.ext_getElem
    · simp [hi1]
    · intro k h1 h2
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
      by_cases hki : k < i.val
      · rw [List.getElem_append_left (by simp [hki])]; simp [hki]
      · have hkeq : k = i.val := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]; simp
  · simp only [WP.spec_ok]
    have hdone : i.val = count.val := by scalar_tac
    rw [← hdone]; exact ⟨ hacc, hser ⟩
termination_by count.val - i.val
decreasing_by scalar_decr_tac

private theorem decode_bytes32_list_loop1.spec (data : Slice Std.U8) (count : Std.Usize)
    (acc : alloc.vec.Vec (Std.Array Std.U8 32#usize)) (i : Std.Usize)
    (hc : count.val * 32 = data.val.length) (hi : i.val ≤ count.val)
    (hacc : acc.val.length = i.val)
    (hser : serializeEach bytes32Desc (acc.val.map fun b => .bytes (bytes b.val)) =
      .ok (List.ofFn fun (k : Fin i.val) => sliceBytes data (k.val * 32) (k.val * 32 + 32))) :
    eip8141.decode_bytes32_list_loop1 data count acc i ⦃ out =>
      out.val.length = count.val ∧
      serializeEach bytes32Desc (out.val.map fun b => .bytes (bytes b.val)) =
        .ok (List.ofFn fun (k : Fin count.val) => sliceBytes data (k.val * 32) (k.val * 32 + 32)) ⦄ := by
  unfold eip8141.decode_bytes32_list_loop1
  spec_split
  · have hilt : i.val < count.val := by scalar_tac
    have hmul_max : i.val * 32 ≤ UScalar.max .Usize := by
      have := data.property; scalar_tac
    step as ⟨ off, hoff ⟩
    step with read_bytes32.spec data off (by omega) as ⟨ a, ha ⟩
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := data.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply decode_bytes32_list_loop1.spec data count acc1 i1 hc (by scalar_tac)
      (by rw [hacc1]; simp [hacc, hi1])
    have happ : ∀ (vs : List Value) (ps : List Bytes) (v : Value) (p : Bytes),
        serializeEach bytes32Desc vs = .ok ps →
        serialize bytes32Desc v = .ok p →
        serializeEach bytes32Desc (vs ++ [v]) = .ok (ps ++ [p]) := by
      intro vs
      induction vs with
      | nil =>
        intro ps v p hs hv
        simp [serializeEach_nil] at hs; subst hs
        simp [serializeEach_cons, hv, serializeEach_nil, Bind.bind, Except.bind, pure, Except.pure]
      | cons x xs ih =>
        intro ps v p hs hv
        simp only [List.cons_append, serializeEach_cons, Bind.bind, Except.bind, pure, Except.pure] at hs ⊢
        cases hx : serialize bytes32Desc x <;> rw [hx] at hs
        · cases hs
        · dsimp only at hs ⊢
          cases hxs : serializeEach bytes32Desc xs <;> rw [hxs] at hs
          · cases hs
          · simp only [Except.ok.injEq] at hs; subst hs
            rw [ih _ v p hxs hv]; rfl
    rw [hacc1, List.map_append, List.map_singleton]
    have ha_ser : serialize bytes32Desc (.bytes (bytes a.val)) = .ok (sliceBytes data (i.val * 32) (i.val * 32 + 32)) := by
      rw [serialize_byteVector32, ha, hoff]
    rw [happ _ _ _ _ hser ha_ser]
    congr 1
    apply List.ext_getElem
    · simp [hi1]
    · intro k h1 h2
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
      by_cases hki : k < i.val
      · rw [List.getElem_append_left (by simp [hki])]; simp [hki]
      · have hkeq : k = i.val := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]; simp
  · simp only [WP.spec_ok]
    have hdone : i.val = count.val := by scalar_tac
    rw [← hdone]; exact ⟨ hacc, hser ⟩
termination_by count.val - i.val
decreasing_by scalar_decr_tac

private theorem decode_bytes32_list_none.spec (data : Slice Std.U8) :
    eip8141.decode_bytes32_list data none ⦃ res =>
      ∀ out, res = .Ok out →
        out.val.length * 32 = data.val.length ∧
        data.val.length < 2 ^ 32 ∧
        serialize (.progressiveList bytes32Desc none)
          (.seq (out.val.map fun b => .bytes (bytes b.val))) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_bytes32_list
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ rem, hrem ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · step as ⟨ count, hcount ⟩
      have hc : count.val * 32 = data.val.length := by
        have hrem0 : data.val.length % 32 = 0 := by scalar_tac
        have hdiv : count.val = data.val.length / 32 := by scalar_tac
        omega
      step with decode_bytes32_list_loop0.spec data count
        (alloc.vec.Vec.with_capacity (Std.Array Std.U8 32#usize) count) 0#usize hc (by scalar_tac)
        (by simp [alloc.vec.Vec.with_capacity])
        (by simp [alloc.vec.Vec.with_capacity, serializeEach_nil])
        as ⟨ out, hout_len, hser ⟩
      intro out' heq; cases heq
      refine ⟨ by omega, hlen, ?_ ⟩
      unfold serialize
      have hfixed : bytes32Desc.isFixed = true := rfl
      simp only [boundCheck, Bind.bind, Except.bind, serializeSequence, hser, hfixed]
      rw [assemble_inline_ok _ (by rw [sum_sizes_ofFn_chunks data 32 count.val (by omega), hc]; exact hlen)]
      rw [foldr_append_ofFn_chunks data 32 count.val (by omega), hc, sliceBytes_full]

private theorem decode_bytes32_list_some.spec (data : Slice Std.U8) (lim : Std.Usize) :
    eip8141.decode_bytes32_list data (some lim) ⦃ res =>
      ∀ out, res = .Ok out →
        out.val.length ≤ lim.val ∧
        out.val.length * 32 = data.val.length ∧
        data.val.length < 2 ^ 32 ∧
        serialize (.list bytes32Desc lim.val)
          (.seq (out.val.map fun b => .bytes (bytes b.val))) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_bytes32_list
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ rem, hrem ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · step as ⟨ count, hcount ⟩
      have hc : count.val * 32 = data.val.length := by
        have hrem0 : data.val.length % 32 = 0 := by scalar_tac
        have hdiv : count.val = data.val.length / 32 := by scalar_tac
        omega
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · have hle_lim : count.val ≤ lim.val := by scalar_tac
        step with decode_bytes32_list_loop1.spec data count
          (alloc.vec.Vec.with_capacity (Std.Array Std.U8 32#usize) count) 0#usize hc (by scalar_tac)
          (by simp [alloc.vec.Vec.with_capacity])
          (by simp [alloc.vec.Vec.with_capacity, serializeEach_nil])
          as ⟨ out, hout_len, hser ⟩
        intro out' heq; cases heq
        refine ⟨ by omega, by omega, hlen, ?_ ⟩
        unfold serialize
        have hle_out : (out.val.map fun b => Value.bytes (bytes b.val)).length ≤ lim.val := by
          simp [hout_len, hle_lim]
        have hfixed : bytes32Desc.isFixed = true := rfl
        simp only [hle_out, ↓reduceIte, serializeSequence, Bind.bind, Except.bind, hser, hfixed]
        rw [assemble_inline_ok _ (by rw [sum_sizes_ofFn_chunks data 32 count.val (by omega), hc]; exact hlen)]
        rw [foldr_append_ofFn_chunks data 32 count.val (by omega), hc, sliceBytes_full]

/-! ## Variable-Length Sequence Offset Table Helpers -/

/-- Valid canonical offset table for a variable-length SSZ sequence slice `data`. -/
private def ValidVarOffsets (data : Slice Std.U8) (offs : List Std.Usize) : Prop :=
  data.val.length < 2 ^ 32 ∧
  ((data.val.length = 0 ∧ offs = []) ∨
   (0 < offs.length ∧
    4 * offs.length ≤ data.val.length ∧
    (∀ h0 : 0 < offs.length, (offs[0]'h0).val = 4 * offs.length) ∧
    (∀ k (hk : k < offs.length),
      (offs[k]'hk).val ≤ data.val.length ∧
      uintBytes 4 (offs[k]'hk).val = sliceBytes data (4 * k) (4 * k + 4)) ∧
    (∀ k (hk : k + 1 < offs.length),
      (offs[k]'(by omega)).val ≤ (offs[k + 1]'hk).val)))

private theorem validVarOffsets_len_lt (data : Slice Std.U8) (offs : List Std.Usize)
    (hv : ValidVarOffsets data offs) : offs.length < 2 ^ 30 := by
  rcases hv with ⟨ hlen, ⟨ _, rfl ⟩ | ⟨ _, h4, _ ⟩ ⟩
  · simp
  · omega

private def offsetEnd (data : Slice Std.U8) (offs : List Std.Usize) (k : Nat) : Nat :=
  if h : k + 1 < offs.length then (offs[k + 1]'h).val else data.val.length

private theorem decode_var_list_offsets_loop.spec (data : Slice Std.U8) (count : Std.Usize)
    (acc : alloc.vec.Vec Std.Usize) (prev i : Std.Usize) (valid : Bool)
    (h4 : count.val * 4 ≤ data.val.length) (hi : i.val ≤ count.val)
    (hvalid : valid = true →
      acc.val.length = i.val ∧
      0 < i.val ∧
      (∀ hlast : i.val - 1 < acc.val.length, (acc.val[i.val - 1]'hlast).val = prev.val) ∧
      prev.val ≤ data.val.length ∧
      (∀ h0 : 0 < acc.val.length, (acc.val[0]'h0).val = count.val * 4) ∧
      (∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        (acc.val[k]'hk').val ≤ data.val.length ∧
        uintBytes 4 (acc.val[k]'hk').val = sliceBytes data (4 * k) (4 * k + 4)) ∧
      (∀ k (hk : k + 1 < i.val) (hk0 : k < acc.val.length) (hk1 : k + 1 < acc.val.length),
        (acc.val[k]'hk0).val ≤ (acc.val[k + 1]'hk1).val)) :
    eip8141.decode_var_list_offsets_loop data count acc prev i valid ⦃ res okb =>
      okb = true →
        res.val.length = count.val ∧
        0 < count.val ∧
        (∀ h0 : 0 < res.val.length, (res.val[0]'h0).val = count.val * 4) ∧
        (∀ k (hk : k < count.val) (hk' : k < res.val.length),
          (res.val[k]'hk').val ≤ data.val.length ∧
          uintBytes 4 (res.val[k]'hk').val = sliceBytes data (4 * k) (4 * k + 4)) ∧
        (∀ k (hk : k + 1 < count.val) (hk0 : k < res.val.length) (hk1 : k + 1 < res.val.length),
          (res.val[k]'hk0).val ≤ (res.val[k + 1]'hk1).val) ⦄ := by
  unfold eip8141.decode_var_list_offsets_loop
  spec_split
  · cases valid with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      intro h; cases h
    | true =>
      simp only [↓reduceIte]
      have hilt : i.val < count.val := by scalar_tac
      rcases hvalid rfl with ⟨ hacc, hipos, hlast, hprevle, hfirst, heach, hmono ⟩
      have hmul_max : i.val * 4 ≤ UScalar.max .Usize := by
        have := data.property; scalar_tac
      step as ⟨ pos, hpos ⟩
      step with read_u32_le.spec data pos (by omega) as ⟨ off, hoff_val, hoff_bytes ⟩
      spec_split
      · apply decode_var_list_offsets_loop.spec data count acc prev i false h4 hi (fun h => by cases h)
      · spec_split
        · apply decode_var_list_offsets_loop.spec data count acc prev i false h4 hi (fun h => by cases h)
        · have hpush_max : acc.val.length < UScalar.max .Usize := by
            have := data.property; scalar_tac
          step as ⟨ acc1, hacc1 ⟩
          step as ⟨ i1, hi1 ⟩
          apply decode_var_list_offsets_loop.spec data count acc1 off i1 true h4 (by scalar_tac)
          intro _
          have hacc1_len : acc1.val.length = i1.val := by rw [hacc1]; simp [hacc, hi1]
          have hget_lt : ∀ k (hk : k < i.val) (h : k < acc1.val.length),
              acc1.val[k]'h = acc.val[k]'(by omega) := fun k hk h => by
            have hq : acc1.val[k]? = acc.val[k]? := by
              rw [hacc1, List.getElem?_append_left (by omega)]
            rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
            exact Option.some.inj hq
          have hget_eq : ∀ (h : i.val < acc1.val.length), acc1.val[i.val]'h = off := fun h => by
            have hq : acc1.val[i.val]? = some off := by
              rw [hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
            rw [List.getElem?_eq_getElem h] at hq
            exact Option.some.inj hq
          refine ⟨ hacc1_len, by omega, ?_, by scalar_tac, ?_, ?_, ?_ ⟩
          · intro hlast'
            have h1eq : i1.val - 1 = i.val := by omega
            have hq : acc1.val[i1.val - 1]? = some off := by
              rw [h1eq, hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
            rw [List.getElem?_eq_getElem hlast'] at hq
            exact congrArg UScalar.val (Option.some.inj hq)
          · intro h0'
            rw [hget_lt 0 (by omega) h0']; exact hfirst (by omega)
          · intro k hk hk'
            by_cases hki : k < i.val
            · rw [hget_lt k hki hk']; exact heach k hki (by omega)
            · have hkeq : k = i.val := by omega
              subst hkeq
              rw [hget_eq hk']
              refine ⟨ by scalar_tac, ?_ ⟩
              simpa [hpos, Nat.mul_comm] using hoff_bytes
          · intro k hk hk0 hk1
            by_cases hk1i : k + 1 < i.val
            · rw [hget_lt k (by omega) hk0, hget_lt (k + 1) hk1i hk1]
              exact hmono k hk1i (by omega) (by omega)
            · have hkeq : k + 1 = i.val := by omega
              have hklast : k = i.val - 1 := by omega
              rw [hget_lt k (by omega) hk0]
              have hq1 : acc1.val[k + 1]? = some off := by
                rw [hkeq, hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
              rw [List.getElem?_eq_getElem hk1] at hq1
              rw [Option.some.inj hq1]
              have hkl : (acc.val[k]'(by omega)).val = prev.val := by
                have := hlast (by omega)
                have hq0 : acc.val[k]? = acc.val[i.val - 1]? := by rw [hklast]
                rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq0
                rw [Option.some.inj hq0]; exact this
              have : prev.val ≤ off.val := by scalar_tac
              omega
  · simp only [WP.spec_ok]
    intro hok
    have hdone : i.val = count.val := by scalar_tac
    rcases hvalid hok with ⟨ hacc, hipos, _, _, hfirst, heach, hmono ⟩
    exact ⟨ by omega, by omega, hfirst, fun k hk hk' => heach k (by omega) hk',
            fun k hk hk0 hk1 => hmono k (by omega) hk0 hk1 ⟩
termination_by (if valid then 1 else 0) + (count.val - i.val)
decreasing_by
  all_goals simp_wf
  all_goals try scalar_tac
  all_goals omega

private theorem decode_var_list_offsets.spec (data : Slice Std.U8) :
    eip8141.decode_var_list_offsets data ⦃ res =>
      ∀ offs, res = .Ok offs → ValidVarOffsets data offs.val ⦄ := by
  unfold eip8141.decode_var_list_offsets
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ bemp, hbemp ⟩
    spec_split
    · simp only [WP.spec_ok]
      intro offs heq; cases heq
      have h0 : data.val.length = 0 := by
        have : data.length = 0 := by simp_all
        simpa [Slice.length] using this
      exact ⟨ hlen, .inl ⟨ h0, by simp [alloc.vec.Vec.new] ⟩ ⟩
    · spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · have hge4 : 4 ≤ data.val.length := by scalar_tac
        step with read_u32_le.spec data 0#usize (by scalar_tac) as ⟨ first, hfirst_val, hfirst_bytes ⟩
        spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · step as ⟨ rem, hrem ⟩
          spec_split
          · simp only [WP.spec_ok]; intro _ h; cases h
          · spec_split
            · simp only [WP.spec_ok]; intro _ h; cases h
            · step as ⟨ count, hcount ⟩
              have h4 : count.val * 4 = first.val := by
                have hf4 : first.val % 4 = 0 := by scalar_tac
                have hc : count.val = first.val / 4 := by scalar_tac
                omega
              have hpos : 0 < count.val := by
                have : 4 ≤ first.val := by scalar_tac
                omega
              have hfle : first.val ≤ data.val.length := by scalar_tac
              have hpush_max : (alloc.vec.Vec.with_capacity Std.Usize count).val.length < UScalar.max .Usize := by
                simp [alloc.vec.Vec.with_capacity]; scalar_tac
              step as ⟨ offs0, hoffs0 ⟩
              step with decode_var_list_offsets_loop.spec data count offs0 first 1#usize true
                (by omega) (by scalar_tac)
                (by
                  intro _
                  have h0val : offs0.val = [first] := by
                    simpa [alloc.vec.Vec.with_capacity] using hoffs0
                  refine ⟨ by simp [h0val], by decide, fun _ => by simp [h0val], hfle, fun _ => by simp [h0val, h4], ?_, ?_ ⟩
                  · intro k hk hk'
                    have h1v : (1#usize).val = 1 := rfl
                    have hk0 : k = 0 := by omega
                    subst hk0
                    simp [h0val, hfle, hfirst_bytes]
                  · intro k hk _ _
                    have h1v : (1#usize).val = 1 := rfl
                    omega)
                as ⟨ offs1, okb, hloop ⟩
              spec_split
              · simp only [WP.spec_ok]
                intro offs heq; cases heq
                rename_i hok
                rcases hloop hok with ⟨ hclen, hcpos, hfirst0, heach, hmono ⟩
                refine ⟨ hlen, .inr ⟨ by omega, by omega, fun h0 => by have := hfirst0 h0; omega, ?_, ?_ ⟩ ⟩
                · intro k hk; exact heach k (by omega) hk
                · intro k hk; exact hmono k (by omega) (by omega) hk
              · simp only [WP.spec_ok]; intro _ h; cases h

/-- Reusable serialization lemma for any variable-length `ProgressiveList[elem]`
decoded via `decode_var_list_offsets`. -/
private theorem serialize_progressiveVarList_of_offsets (elem : Desc) (hvar : elem.isFixed = false)
    (data : Slice Std.U8) (offs : List Std.Usize) (hv : ValidVarOffsets data offs)
    (vals : List Value) (hlen_vals : vals.length = offs.length)
    (heach : ∀ k (hk : k < offs.length),
      serialize elem (vals[k]'(by omega)) =
        .ok (sliceBytes data (offs[k]'hk).val (offsetEnd data offs k))) :
    serialize (.progressiveList elem none) (.seq vals) = .ok (bytes data.val) := by
  unfold serialize
  simp only [boundCheck, Bind.bind, Except.bind, pure, Except.pure, serializeSequence]
  rcases hv with ⟨ hlen_lt, ⟨ h0, rfl ⟩ | ⟨ hpos, h4, hfirst0, hoff_each, hmono ⟩ ⟩
  · cases vals with
    | nil =>
      simp [serializeEach_nil, assemble, headWidth_nil, bodyWidth_nil, headOf_nil, bodiesOf_nil,
        bytesPerOffset, pure, Except.pure]
      have : data.val = [] := List.eq_nil_of_length_eq_zero h0
      simp [bytes, this]
    | cons _ _ => simp at hlen_vals
  · let parts : List Bytes := List.ofFn fun (k : Fin offs.length) =>
      sliceBytes data (offs[k.val]'k.isLt).val (offsetEnd data offs k.val)
    have hserEach : serializeEach elem vals = .ok parts := by
      have hgen : ∀ (m : Nat) (hm : m ≤ offs.length),
          serializeEach elem (vals.take m) =
            .ok (List.ofFn fun (k : Fin m) =>
              sliceBytes data (offs[k.val]'(by omega)).val (offsetEnd data offs k.val)) := by
        intro m hm
        induction m with
        | zero => simp [serializeEach_nil]
        | succ m ih =>
          have htake : vals.take (m + 1) = vals.take m ++ [vals[m]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htake]
          have happ : ∀ (vs : List Value) (ps : List Bytes) (v : Value) (p : Bytes),
              serializeEach elem vs = .ok ps →
              serialize elem v = .ok p →
              serializeEach elem (vs ++ [v]) = .ok (ps ++ [p]) := by
            intro vs
            induction vs with
            | nil =>
              intro ps v p hs hv'
              simp [serializeEach_nil] at hs; subst hs
              simp [serializeEach_cons, hv', serializeEach_nil, Bind.bind, Except.bind, pure, Except.pure]
            | cons x xs ih2 =>
              intro ps v p hs hv'
              simp only [List.cons_append, serializeEach_cons, Bind.bind, Except.bind, pure, Except.pure] at hs ⊢
              cases hx : serialize elem x <;> rw [hx] at hs
              · cases hs
              · dsimp only at hs ⊢
                cases hxs : serializeEach elem xs <;> rw [hxs] at hs
                · cases hs
                · simp only [Except.ok.injEq] at hs; subst hs
                  rw [ih2 _ v p hxs hv']; rfl
          rw [happ _ _ _ _ (ih (by omega)) (heach m (by omega))]
          congr 1
          rw [ofFn_succ_eq_append m]
      have htake_all : vals.take offs.length = vals := by
        rw [← hlen_vals, List.take_length]
      have := hgen offs.length (le_refl _)
      rw [htake_all] at this
      exact this
    rw [hserEach]; dsimp only
    simp only [hvar, assemble, List.map_const']
    have hhw : headWidth (List.zipWith Prod.mk (List.replicate parts.length false) parts) = 4 * offs.length := by
      have : ∀ (ps : List Bytes), headWidth (List.zipWith Prod.mk (List.replicate ps.length false) ps) = 4 * ps.length := by
        intro ps
        induction ps with
        | nil => simp [headWidth_nil]
        | cons p ps ih =>
          simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, headWidth_cons,
            Bool.false_eq_true, ↓reduceIte, bytesPerOffset]
          omega
      simpa [parts] using this parts
    have hpart_le : ∀ k (hk : k < offs.length), (offs[k]'hk).val ≤ offsetEnd data offs k ∧
        offsetEnd data offs k ≤ data.val.length := by
      intro k hk
      unfold offsetEnd
      split
      · rename_i hk1
        exact ⟨ hmono k hk1, (hoff_each (k + 1) hk1).1 ⟩
      · exact ⟨ (hoff_each k hk).1, le_refl _ ⟩
    have hbw_head_body : ∀ (d i : Nat) (hi : i ≤ offs.length) (hd : offs.length - i = d),
        let tailParts := List.ofFn fun (j : Fin d) =>
          sliceBytes data (offs[i + j.val]'(by omega)).val (offsetEnd data offs (i + j.val))
        let startOff := if h : i < offs.length then (offs[i]'h).val else data.val.length
        bodyWidth (List.zipWith Prod.mk (List.replicate tailParts.length false) tailParts) = data.val.length - startOff ∧
        headOf startOff (List.zipWith Prod.mk (List.replicate tailParts.length false) tailParts) =
          sliceBytes data (4 * i) (4 * offs.length) ∧
        bodiesOf (List.zipWith Prod.mk (List.replicate tailParts.length false) tailParts) =
          sliceBytes data startOff data.val.length := by
      intro d
      induction d with
      | zero =>
        intro i hi hd
        have hieq : i = offs.length := by omega
        subst hieq
        simp [bodyWidth_nil, headOf_nil, bodiesOf_nil, sliceBytes_empty]
      | succ d ih =>
        intro i hi hd
        have hilt : i < offs.length := by omega
        let headP := sliceBytes data (offs[i]'hilt).val (offsetEnd data offs i)
        let tailParts := List.ofFn fun (j : Fin (d + 1)) =>
          sliceBytes data (offs[i + j.val]'(by omega)).val (offsetEnd data offs (i + j.val))
        let nextParts := List.ofFn fun (j : Fin d) =>
          sliceBytes data (offs[(i + 1) + j.val]'(by omega)).val (offsetEnd data offs ((i + 1) + j.val))
        have hcons : tailParts = headP :: nextParts := by
          apply List.ext_getElem
          · simp [tailParts, nextParts]
          · intro k h1 h2
            cases k with
            | zero => simp only [tailParts, headP, List.getElem_cons_zero, List.getElem_ofFn, Nat.add_zero]
            | succ k =>
              simp only [tailParts, nextParts, List.getElem_cons_succ, List.getElem_ofFn]
              have : i + (k + 1) = (i + 1) + k := by omega
              simp [this]
        have hnext_start : (offs[i]'hilt).val + headP.size =
            if h : i + 1 < offs.length then (offs[i + 1]'h).val else data.val.length := by
          have ⟨h1, h2⟩ := hpart_le i hilt
          have hsz : headP.size = offsetEnd data offs i - (offs[i]'hilt).val := sliceBytes_size data h1 h2
          rw [hsz]
          have hadd : (offs[i]'hilt).val + (offsetEnd data offs i - (offs[i]'hilt).val) = offsetEnd data offs i := by omega
          rw [hadd]; rfl
        have ⟨hbw_next, hho_next, hbo_next⟩ := ih (i + 1) (by omega) (by omega)
        have hstart_i : (if h : i < offs.length then (offs[i]'h).val else data.val.length) = (offs[i]'hilt).val := by
          simp [hilt]
        rw [hstart_i]
        change bodyWidth (List.zipWith Prod.mk (List.replicate tailParts.length false) tailParts) =
              data.val.length - (offs[i]'hilt).val ∧
            headOf (offs[i]'hilt).val (List.zipWith Prod.mk (List.replicate tailParts.length false) tailParts) =
              sliceBytes data (4 * i) (4 * offs.length) ∧
            bodiesOf (List.zipWith Prod.mk (List.replicate tailParts.length false) tailParts) =
              sliceBytes data (offs[i]'hilt).val data.val.length
        rw [hcons]
        simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, bodyWidth_cons_variable,
          headOf_cons_variable, bodiesOf_cons_variable, bytesPerOffset]
        have ⟨h1, h2⟩ := hpart_le i hilt
        have hsz : headP.size = offsetEnd data offs i - (offs[i]'hilt).val := sliceBytes_size data h1 h2
        refine ⟨ ?_, ?_, ?_ ⟩
        · rw [hbw_next]
          have : offsetEnd data offs i = if h : i + 1 < offs.length then (offs[i + 1]'h).val else data.val.length := rfl
          omega
        · rw [hnext_start, hho_next, (hoff_each i hilt).2]
          have : 4 * (i + 1) = 4 * i + 4 := by omega
          rw [this]
          exact sliceBytes_append data (by omega) (by omega)
        · rw [hbo_next]
          have : (if h : i + 1 < offs.length then (offs[i + 1]'h).val else data.val.length) =
              offsetEnd data offs i := rfl
          rw [this]
          exact sliceBytes_append data h1 h2
    have ⟨hbw0, hho0, hbo0⟩ := hbw_head_body offs.length 0 (Nat.zero_le _) (by omega)
    have hparts_eq : (List.ofFn fun (j : Fin offs.length) =>
        sliceBytes data (offs[0 + j.val]'(by omega)).val (offsetEnd data offs (0 + j.val))) = parts := by
      apply List.ext_getElem
      · simp [parts]
      · intro k h1 h2; simp only [parts, List.getElem_ofFn, Nat.zero_add]
    have hstart0 : (if h : 0 < offs.length then (offs[0]'h).val else data.val.length) = 4 * offs.length := by
      simp [hpos, hfirst0 hpos]
    rw [hparts_eq, hstart0] at hbw0 hho0 hbo0
    rw [hhw, hbw0, hho0, hbo0]
    have htot : 4 * offs.length + (data.val.length - 4 * offs.length) = data.val.length := by omega
    rw [htot]
    have hnot : ¬ (data.val.length ≥ 2 ^ (8 * bytesPerOffset)) := by simp [bytesPerOffset]; omega
    simp only [hnot, ↓reduceIte, pure, Except.pure]
    rw [sliceBytes_append data (Nat.zero_le _) h4, sliceBytes_full]

/-! ## List Capacity

The list decoders reserve `min(count, len / MIN_*_ITEM)` slots, not `count`: the count comes
from the first offset of the input, so it is not a bound on the items the input can hold. The
capacity has no effect on the decoded value, and these specs only show that computing it does
not fail. -/

theorem MIN_FRAME_ITEM.spec : eip8141.MIN_FRAME_ITEM ⦃ r => r.val = 79 ⦄ := by
  unfold eip8141.MIN_FRAME_ITEM
  step as ⟨ i, hi ⟩
  step as ⟨ j, hj ⟩
  scalar_tac

theorem MIN_LOG_ITEM.spec : eip8141.MIN_LOG_ITEM ⦃ r => r.val = 32 ⦄ := by
  unfold eip8141.MIN_LOG_ITEM
  step as ⟨ i, hi ⟩
  scalar_tac

theorem MIN_FRAME_RECEIPT_ITEM.spec :
    eip8141.MIN_FRAME_RECEIPT_ITEM ⦃ r => r.val = 26 ⦄ := by
  unfold eip8141.MIN_FRAME_RECEIPT_ITEM
  step as ⟨ i, hi ⟩
  step as ⟨ j, hj ⟩
  scalar_tac

theorem list_capacity.spec (count len min_item : Std.Usize) (h : min_item.val ≠ 0) :
    eip8141.list_capacity count len min_item ⦃ r =>
      r.val = min count.val (len.val / min_item.val) ⦄ := by
  unfold eip8141.list_capacity
  step as ⟨ max, hmax ⟩
  split <;> simp only [WP.spec_ok] <;> scalar_tac

/-! ## EIP-8141 Transaction Decoders -/

private theorem decode_basic_frame.spec (data : Slice Std.U8) :
    eip8141.decode_basic_frame data ⦃ res =>
      ∀ f, res = .Ok f →
        BasicFrameBounded f ∧
        serialize basicFrameDesc (basicFrameToValue f) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_basic_frame
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hge74 : 74 ≤ data.val.length := by scalar_tac
      step with read_u32_le.spec data 70#usize (by scalar_tac) as ⟨ doff, hdoff_val, hdoff_bytes ⟩
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · have hdoff74 : doff.val = 74 := by scalar_tac
        spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · step as ⟨ fmode, hfmode ⟩
          step as ⟨ fflags, hfflags ⟩
          step with read_bytes20.spec data 2#usize (by scalar_tac) as ⟨ target, htarget ⟩
          step with read_u64_le.spec data 22#usize (by scalar_tac) as ⟨ gexec, _, hgexec ⟩
          step with read_u64_le.spec data 30#usize (by scalar_tac) as ⟨ gstate, _, hgstate ⟩
          step with read_bytes32.spec data 38#usize (by scalar_tac) as ⟨ val, hval ⟩
          step as ⟨ tailSlice, htail_val, htail_len ⟩
          step with copy_bytes.spec tailSlice as ⟨ pdata, hpdata ⟩
          intro f heq; cases heq
          have hpdata_val : pdata.val = data.val.drop 74 := by
            rw [hpdata, htail_val, hdoff74]
          have hpdata_len : pdata.val.length < 2 ^ 32 := by
            rw [hpdata_val, List.length_drop]; omega
          refine ⟨ hpdata_len, ?_ ⟩
          have hgas_ser : serialize frameGasAmountsDesc
              (frameGasAmountsToValue { execution := gexec, state := gstate }) =
              .ok (sliceBytes data 22 38) := by
            unfold serialize frameGasAmountsDesc frameGasAmountsToValue
            have hfix2 : List.map Desc.isFixed [.uint 8, .uint 8] = [true, true] := by decide
            simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
              hgexec, hgstate, Bind.bind, Except.bind, pure, Except.pure, hfix2, assemble,
              List.zipWith_cons_cons, List.zipWith_nil_left, headWidth_cons, headWidth_nil,
              bodyWidth_cons_inline, bodyWidth_nil, headOf_cons_inline, headOf_nil,
              bodiesOf_cons_inline, bodiesOf_nil, ↓reduceIte,
              sliceBytes_size data (by omega : 22 ≤ 30) (by omega),
              sliceBytes_size data (by omega : 30 ≤ 38) (by omega),
              bytesPerOffset, _root_.Array.append_empty, _root_.Array.empty_append]
            simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.add_zero,
              show ¬ (16 ≥ 4294967296) by decide, ↓reduceIte, pure, Except.pure]
            rw [sliceBytes_append data (by omega) (by omega)]
          have hpdata_ser : serialize progressiveByteListDesc (byteListToValue pdata) =
              .ok (sliceBytes data 74 data.val.length) := by
            rw [serialize_progressiveByteList pdata hpdata_len, hpdata_val, sliceBytes_drop data hge74]
          have hfmode_b : #[UInt8.ofNat fmode.val] = sliceBytes data 0 1 := by
            rw [sliceBytes_singleton data (by omega), hfmode]
          have hfflags_b : #[UInt8.ofNat fflags.val] = sliceBytes data 1 2 := by
            rw [sliceBytes_singleton data (by omega), hfflags]
          have hval_ser : serialize (.uint 32) (uint256ToValue val) = .ok (sliceBytes data 38 70) := by
            rw [serialize_uint32_slice, hval]
          have htarg_ser : serialize executionAddressDesc (.bytes (bytes target.val)) =
              .ok (sliceBytes data 2 22) := by
            rw [serialize_byteVector20, htarget]
          unfold serialize basicFrameDesc basicFrameToValue
          simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
            serialize_u8, hfmode_b, hfflags_b, htarg_ser, hgas_ser, hval_ser, hpdata_ser,
            Bind.bind, Except.bind, pure, Except.pure]
          have hfix : (List.map Desc.isFixed
              [.uint 1, .uint 1, executionAddressDesc, frameGasAmountsDesc, .uint 32, progressiveByteListDesc]) =
              [true, true, true, true, true, false] := by decide
          rw [hfix]
          simp only [assemble, List.zipWith_cons_cons, List.zipWith_nil_left,
            headWidth_cons, headWidth_nil, bodyWidth_cons_inline, bodyWidth_cons_variable, bodyWidth_nil,
            headOf_cons_inline, headOf_cons_variable, headOf_nil,
            bodiesOf_cons_inline, bodiesOf_cons_variable, bodiesOf_nil,
            ↓reduceIte, Bool.false_eq_true, bytesPerOffset,
            sliceBytes_size data (by omega : 0 ≤ 1) (by omega),
            sliceBytes_size data (by omega : 1 ≤ 2) (by omega),
            sliceBytes_size data (by omega : 2 ≤ 22) (by omega),
            sliceBytes_size data (by omega : 22 ≤ 38) (by omega),
            sliceBytes_size data (by omega : 38 ≤ 70) (by omega),
            sliceBytes_size data (by omega : 74 ≤ data.val.length) (le_refl _),
            _root_.Array.append_empty, _root_.Array.empty_append, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]
          have hnot : ¬ (74 + (data.val.length - 74) ≥ 2 ^ (8 * 4)) := by omega
          simp only [hnot, ↓reduceIte, pure, Except.pure]
          have hoff74 : uintBytes 4 74 = sliceBytes data 70 74 := by
            simpa [hdoff74] using hdoff_bytes
          rw [hoff74]
          simp only [← _root_.Array.append_assoc,
            sliceBytes_append data (by omega : 0 ≤ 1) (by omega : 1 ≤ 2),
            sliceBytes_append data (by omega : 0 ≤ 2) (by omega : 2 ≤ 22),
            sliceBytes_append data (by omega : 0 ≤ 22) (by omega : 22 ≤ 38),
            sliceBytes_append data (by omega : 0 ≤ 38) (by omega : 38 ≤ 70),
            sliceBytes_append data (by omega : 0 ≤ 70) (by omega : 70 ≤ 74),
            sliceBytes_append data (by omega : 0 ≤ 74) hge74,
            sliceBytes_full]

private theorem decode_frame.spec (data : Slice Std.U8) :
    eip8141.decode_frame data ⦃ res =>
      ∀ f, res = .Ok f →
        FrameBounded f ∧
        serialize frameDesc (frameToValue f) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_frame
  step as ⟨ bemp, hbemp ⟩
  spec_split
  · simp only [WP.spec_ok]; intro _ h; cases h
  · have hge1 : 1 ≤ data.val.length := by
      have hne : ¬ (data.length = 0) := by simp_all
      have hlen_eq : data.length = data.val.length := rfl
      omega
    step as ⟨ sel, hsel ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hsel1 : sel.val = 1 := by
        have : sel = eip8141.UNION_SELECTOR_BASIC := by scalar_tac
        simp [this, eip8141.UNION_SELECTOR_BASIC]
      step as ⟨ tailSlice, htail_val, htail_len ⟩
      step with decode_basic_frame.spec tailSlice as ⟨ r, hr ⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok inner =>
        rcases hr inner rfl with ⟨ hfb, hser ⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        intro f heq; cases heq
        refine ⟨ hfb, ?_ ⟩
        unfold serialize frameDesc frameToValue
        simp [lookupOption, checkSelector, minSelector, maxSelector, Bind.bind, Except.bind, Functor.map, Except.map, hser]
        have h1 : (#[1] : Bytes) = sliceBytes data 0 1 := by
          rw [sliceBytes_singleton data (by omega), ← hsel, hsel1]; rfl
        have htail_b : bytes tailSlice.val = sliceBytes data 1 data.val.length := by
          rw [htail_val, sliceBytes_drop data hge1]
        rw [h1, htail_b, sliceBytes_append data (by omega) hge1, sliceBytes_full]; rfl

private theorem decode_basic_tx_payload_loop_aux.spec
    (frames_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize) (hv : ValidVarOffsets frames_slice offs.val) :
    ∀ (d : Nat) (acc : alloc.vec.Vec eip8141.Frame) (i : Std.Usize) (err : Option merkle40.Merkle40Error)
      (hi : i.val ≤ offs.val.length) (hd : offs.val.length - i.val = d)
      (hinv : err = none →
      acc.val.length = i.val ∧
      (∀ f ∈ acc.val, FrameBounded f) ∧
      ∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        serialize frameDesc (frameToValue (acc.val[k]'hk')) =
          .ok (sliceBytes frames_slice (offs.val[k]'(by omega)).val (offsetEnd frames_slice offs.val k))) ,
    eip8141.decode_basic_tx_payload_loop frames_slice offs acc i err ⦃ res err' =>
      err' = none →
        res.val.length = offs.val.length ∧
        (∀ f ∈ res.val, FrameBounded f) ∧
        ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
          serialize frameDesc (frameToValue (res.val[k]'hk')) =
            .ok (sliceBytes frames_slice (offs.val[k]'hk).val (offsetEnd frames_slice offs.val k)) ⦄ := by
  intro d
  induction d with
  | zero =>
    intro acc i err hi hd hinv
    unfold eip8141.decode_basic_tx_payload_loop
    dsimp only
    spec_split
    · scalar_tac
    · simp only [WP.spec_ok]
      intro herr
      have hdone : i.val = offs.val.length := by omega
      rcases hinv herr with ⟨ hacc, hb_all, hser_all ⟩
      exact ⟨ by omega, hb_all, fun k hk hk' => hser_all k (by omega) hk' ⟩
  | succ d ih =>
    intro acc i err hi hd hinv
    unfold eip8141.decode_basic_tx_payload_loop
    dsimp only
    spec_split
    · cases err with
      | some e =>
        simp [core.option.Option.is_none]
      | none =>
        simp [core.option.Option.is_none]
        have hilt : i.val < offs.val.length := by scalar_tac
        rcases hinv rfl with ⟨ hacc, hfb_acc, hser_acc ⟩
        step as ⟨ startOff, hstart ⟩
        step as ⟨ i1, hi1 ⟩
        have hstart_le : startOff.val ≤ frames_slice.val.length := by
          rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, _ ⟩ ⟩
          · simp [hnil] at hilt
          · rw [hstart]; exact (heach i.val hilt).1
        step with (show (if i1.val < offs.val.length
            then offs.index_usize i1
            else ok (Slice.len frames_slice)) ⦃ endOff =>
              endOff.val = offsetEnd frames_slice offs.val i.val ∧
              startOff.val ≤ endOff.val ∧ endOff.val ≤ frames_slice.val.length ⦄ by
          split
          · rename_i hlt_i1
            have hi1lt : i.val + 1 < offs.val.length := by omega
            step as ⟨ eo, heo ⟩
            rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, hmono ⟩ ⟩
            · simp [hnil] at hi1lt
            · refine ⟨ by simp [offsetEnd, hi1lt, heo, hi1], ?_, ?_ ⟩
              · rw [hstart, heo]; simpa [hi1] using hmono i.val hi1lt
              · rw [heo]; simpa [hi1] using (heach (i.val + 1) hi1lt).1
          · rename_i hge_i1
            simp only [WP.spec_ok]
            have hnotlt : ¬ (i.val + 1 < offs.val.length) := by omega
            exact ⟨ by simp [offsetEnd, hnotlt, Slice.len], hstart_le, le_refl _ ⟩)
          as ⟨ endOff, hend_val, hse, hel ⟩
        step as ⟨ itemSlice, hitem_val, hitem_len ⟩
        step with decode_frame.spec itemSlice as ⟨ rf, hrf ⟩
        cases rf with
        | Err e =>
          simp only [bind_ok]
          apply ih acc i1 (some e) (by scalar_tac) (by omega)
            (fun h => by cases h)
        | Ok fr =>
          dsimp only
          rcases hrf fr rfl with ⟨ hfrb, hfr_ser ⟩
          have hpush_max : acc.val.length < UScalar.max .Usize := by
            have := offs.property; scalar_tac
          step as ⟨ acc1, hacc1 ⟩
          apply ih acc1 i1 none (by scalar_tac) (by omega)
          intro _
          have hacc1_len : acc1.val.length = i1.val := by rw [hacc1]; simp [hacc, hi1]
          refine ⟨ hacc1_len, ?_, ?_ ⟩
          · intro f hf
            rw [hacc1, List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hfb_acc f hf
            · exact hfrb
          · intro k hk hk'
            by_cases hki : k < i.val
            · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
                have hq : acc1.val[k]? = acc.val[k]? := by
                  rw [hacc1, List.getElem?_append_left (by omega)]
                rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hget]; exact hser_acc k hki (by omega)
            · have hkeq : k = i.val := by omega
              subst hkeq
              have hget : ∀ h, acc1.val[i.val]'h = fr := fun h => by
                have hq : acc1.val[i.val]? = some fr := by
                  rw [hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
                rw [List.getElem?_eq_getElem h] at hq
                exact Option.some.inj hq
              rw [hget, hfr_ser, hitem_val]
              simp [sliceBytes, hstart, hend_val]
    · simp only [WP.spec_ok]
      intro herr
      have hdone : i.val = offs.val.length := by scalar_tac
      rcases hinv herr with ⟨ hacc, hb_all, hser_all ⟩
      exact ⟨ by omega, hb_all, fun k hk hk' => hser_all k (by omega) hk' ⟩

private theorem decode_basic_tx_payload_loop.spec
    (frames_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize)
    (acc : alloc.vec.Vec eip8141.Frame) (i : Std.Usize) (err : Option merkle40.Merkle40Error)
    (hv : ValidVarOffsets frames_slice offs.val) (hi : i.val ≤ offs.val.length)
    (hinv : err = none →
      acc.val.length = i.val ∧
      (∀ f ∈ acc.val, FrameBounded f) ∧
      ∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        serialize frameDesc (frameToValue (acc.val[k]'hk')) =
          .ok (sliceBytes frames_slice (offs.val[k]'(by omega)).val (offsetEnd frames_slice offs.val k))) :
    eip8141.decode_basic_tx_payload_loop frames_slice offs acc i err ⦃ res err' =>
      err' = none →
        res.val.length = offs.val.length ∧
        (∀ f ∈ res.val, FrameBounded f) ∧
        ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
          serialize frameDesc (frameToValue (res.val[k]'hk')) =
            .ok (sliceBytes frames_slice (offs.val[k]'hk).val (offsetEnd frames_slice offs.val k)) ⦄ :=
  decode_basic_tx_payload_loop_aux.spec frames_slice offs hv (offs.val.length - i.val) acc i err hi rfl hinv

private theorem decode_basic_tx_payload.spec (data : Slice Std.U8) :
    eip8141.decode_basic_tx_payload data ⦃ res =>
      ∀ p, res = .Ok p →
        BasicTxPayloadBounded p ∧
        serialize basicFrameTxPayloadDesc (basicTxPayloadToValue p) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_basic_tx_payload
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hge136 : 136 ≤ data.val.length := by scalar_tac
      step with read_u32_le.spec data 32#usize (by scalar_tac) as ⟨ o_nk, ho_nk_v, ho_nk_b ⟩
      step with read_u32_le.spec data 64#usize (by scalar_tac) as ⟨ o_fr, ho_fr_v, ho_fr_b ⟩
      step with read_u32_le.spec data 132#usize (by scalar_tac) as ⟨ o_bl, ho_bl_v, ho_bl_b ⟩
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · spec_split
          · simp only [WP.spec_ok]; intro _ h; cases h
          · spec_split
            · simp only [WP.spec_ok]; intro _ h; cases h
            · have ho136 : o_nk.val = 136 := by scalar_tac
              have hle1 : 136 ≤ o_fr.val := by scalar_tac
              have hle2 : o_fr.val ≤ o_bl.val := by scalar_tac
              have hle3 : o_bl.val ≤ data.val.length := by scalar_tac
              step with read_bytes32.spec data 0#usize (by scalar_tac) as ⟨ cid, hcid ⟩
              step with read_u64_le.spec data 36#usize (by scalar_tac) as ⟨ nonce, _, hnonce ⟩
              step with read_bytes20.spec data 44#usize (by scalar_tac) as ⟨ sender, hsender ⟩
              step with read_bytes32.spec data 68#usize (by scalar_tac) as ⟨ mfee, hmfee ⟩
              step with read_bytes32.spec data 100#usize (by scalar_tac) as ⟨ pfee, hpfee ⟩
              step as ⟨ nkSlice, hnk_val, hnk_len ⟩
              step with decode_uint256_list.spec nkSlice as ⟨ rnk, hrnk ⟩
              cases rnk with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              | Ok nks =>
                rcases hrnk nks rfl with ⟨ hnk_mul, hnk_lt, hnk_ser ⟩
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                step as ⟨ frSlice, hfr_val, hfr_len ⟩
                step with decode_var_list_offsets.spec frSlice as ⟨ rfo, hrfo ⟩
                cases rfo with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                | Ok foffs =>
                  have hfv : ValidVarOffsets frSlice foffs.val := hrfo foffs rfl
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                  step with MIN_FRAME_ITEM.spec as ⟨ minItem, hminItem ⟩
                  step with list_capacity.spec _ _ minItem (by omega) as ⟨ cap, _ ⟩
                  step with decode_basic_tx_payload_loop.spec frSlice foffs
                    (alloc.vec.Vec.with_capacity eip8141.Frame cap) 0#usize none
                    hfv (by scalar_tac)
                    (fun _ => ⟨ by simp [alloc.vec.Vec.with_capacity], fun _ h => by simp [alloc.vec.Vec.with_capacity] at h,
                      fun k hk _ => by have : (0#usize).val = 0 := rfl; omega ⟩)
                    as ⟨ frames, err, hfloop ⟩
                  cases err with
                  | some e =>
                    simp only [WP.spec_ok]; intro _ h; cases h
                  | none =>
                    rcases hfloop rfl with ⟨ hflen, hfeach, hfser_each ⟩
                    step as ⟨ blSlice, hbl_val, hbl_len ⟩
                    step with decode_bytes32_list_none.spec blSlice as ⟨ rbl, hrbl ⟩
                    cases rbl with
                    | Err e =>
                      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                    | Ok blobs =>
                      rcases hrbl blobs rfl with ⟨ hbl_mul, hbl_lt, hbl_ser ⟩
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
                      intro p heq; cases heq
                      have hfr_b : frames.val.length < 2 ^ 30 := by
                        have := validVarOffsets_len_lt frSlice foffs.val hfv; omega
                      have hbl_b : blobs.val.length < 2 ^ 30 := by omega
                      refine ⟨ ⟨ by dsimp only; omega, hfr_b, hfeach, hbl_b ⟩, ?_ ⟩
                      have hfees_ser : serialize frameTxFeesDesc
                          (frameTxFeesToValue { max_fee := mfee, max_priority_fee_per_gas := pfee }) =
                          .ok (sliceBytes data 68 132) := by
                        unfold serialize frameTxFeesDesc frameTxFeesToValue
                        have hm1 : serialize (.uint 32) (uint256ToValue mfee) = .ok (sliceBytes data 68 100) := by
                          rw [serialize_uint32_slice, hmfee]
                        have hp1 : serialize (.uint 32) (uint256ToValue pfee) = .ok (sliceBytes data 100 132) := by
                          rw [serialize_uint32_slice, hpfee]
                        have hfix2 : List.map Desc.isFixed [.uint 32, .uint 32] = [true, true] := by decide
                        simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                          hm1, hp1, Bind.bind, Except.bind, pure, Except.pure, hfix2, assemble,
                          List.zipWith_cons_cons, List.zipWith_nil_left, headWidth_cons, headWidth_nil,
                          bodyWidth_cons_inline, bodyWidth_nil, headOf_cons_inline, headOf_nil,
                          bodiesOf_cons_inline, bodiesOf_nil, ↓reduceIte,
                          sliceBytes_size data (by omega : 68 ≤ 100) (by omega),
                          sliceBytes_size data (by omega : 100 ≤ 132) (by omega),
                          bytesPerOffset, _root_.Array.append_empty, _root_.Array.empty_append]
                        simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.add_zero,
                          show ¬ (64 ≥ 4294967296) by decide, ↓reduceIte, pure, Except.pure]
                        rw [sliceBytes_append data (by omega) (by omega)]
                      have hfr_ser : serialize (.progressiveList frameDesc none)
                          (.seq (frames.val.map frameToValue)) = .ok (sliceBytes data o_fr.val o_bl.val) := by
                        have h := serialize_progressiveVarList_of_offsets frameDesc (by decide) frSlice foffs.val hfv
                          (frames.val.map frameToValue) (by simp [hflen])
                          (fun k hk => by simpa using hfser_each k hk (by omega))
                        simpa [hfr_val, sliceBytes] using h
                      have hnk_ser' : serialize (.progressiveList (.uint 32) none)
                          (.seq (nks.val.map uint256ToValue)) = .ok (sliceBytes data 136 o_fr.val) := by
                        simpa [hnk_val, ho136, sliceBytes] using hnk_ser
                      have hbl_ser' : serialize (.progressiveList bytes32Desc none)
                          (.seq (blobs.val.map fun b => .bytes (bytes b.val))) =
                          .ok (sliceBytes data o_bl.val data.val.length) := by
                        simpa [hbl_val, sliceBytes_drop data hle3] using hbl_ser
                      have hcid_ser : serialize (.uint 32) (uint256ToValue cid) = .ok (sliceBytes data 0 32) := by
                        rw [serialize_uint32_slice, hcid]
                      have hsend_ser : serialize executionAddressDesc (.bytes (bytes sender.val)) =
                          .ok (sliceBytes data 44 64) := by
                        rw [serialize_byteVector20, hsender]
                      unfold serialize basicFrameTxPayloadDesc basicTxPayloadToValue
                      simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                        hcid_ser, hnk_ser', hnonce, hsend_ser, hfr_ser, hfees_ser, hbl_ser',
                        Bind.bind, Except.bind, pure, Except.pure]
                      have hfix : (List.map Desc.isFixed
                          [.uint 32, .progressiveList (.uint 32) none, .uint 8, executionAddressDesc,
                           .progressiveList frameDesc none, frameTxFeesDesc, .progressiveList bytes32Desc none]) =
                          [true, false, true, true, false, true, false] := by decide
                      rw [hfix]
                      simp only [assemble, List.zipWith_cons_cons, List.zipWith_nil_left,
                        headWidth_cons, headWidth_nil, bodyWidth_cons_inline, bodyWidth_cons_variable, bodyWidth_nil,
                        headOf_cons_inline, headOf_cons_variable, headOf_nil,
                        bodiesOf_cons_inline, bodiesOf_cons_variable, bodiesOf_nil,
                        ↓reduceIte, Bool.false_eq_true, bytesPerOffset,
                        sliceBytes_size data (by omega : 0 ≤ 32) (by omega),
                        sliceBytes_size data (by omega : 36 ≤ 44) (by omega),
                        sliceBytes_size data (by omega : 44 ≤ 64) (by omega),
                        sliceBytes_size data (by omega : 68 ≤ 132) (by omega),
                        sliceBytes_size data hle1 (by omega),
                        sliceBytes_size data hle2 hle3,
                        sliceBytes_size data hle3 (le_refl _),
                        _root_.Array.append_empty, _root_.Array.empty_append, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]
                      have htot : 136 + (o_fr.val - 136 + (o_bl.val - o_fr.val + (data.val.length - o_bl.val))) =
                          data.val.length := by omega
                      have hnot : ¬ (136 + (o_fr.val - 136 + (o_bl.val - o_fr.val + (data.val.length - o_bl.val))) ≥ 2 ^ (8 * 4)) := by omega
                      simp only [hnot, ↓reduceIte, pure, Except.pure]
                      have ho1 : uintBytes 4 136 = sliceBytes data 32 36 := by simpa [ho136] using ho_nk_b
                      have ho2 : uintBytes 4 (136 + (o_fr.val - 136)) = sliceBytes data 64 68 := by
                        rw [show 136 + (o_fr.val - 136) = o_fr.val by omega]; exact ho_fr_b
                      have ho3 : uintBytes 4 (136 + (o_fr.val - 136) + (o_bl.val - o_fr.val)) =
                          sliceBytes data 132 136 := by
                        rw [show 136 + (o_fr.val - 136) + (o_bl.val - o_fr.val) = o_bl.val by omega]; exact ho_bl_b
                      rw [ho1, ho2, ho3]
                      simp only [← _root_.Array.append_assoc,
                        sliceBytes_append data (by omega : 0 ≤ 32) (by omega : 32 ≤ 36),
                        sliceBytes_append data (by omega : 0 ≤ 36) (by omega : 36 ≤ 44),
                        sliceBytes_append data (by omega : 0 ≤ 44) (by omega : 44 ≤ 64),
                        sliceBytes_append data (by omega : 0 ≤ 64) (by omega : 64 ≤ 68),
                        sliceBytes_append data (by omega : 0 ≤ 68) (by omega : 68 ≤ 132),
                        sliceBytes_append data (by omega : 0 ≤ 132) (by omega : 132 ≤ 136),
                        sliceBytes_append data (by omega : 0 ≤ 136) hle1,
                        sliceBytes_append data (by omega : 0 ≤ o_fr.val) hle2,
                        sliceBytes_append data (by omega : 0 ≤ o_bl.val) hle3,
                        sliceBytes_full]

private theorem decode_transaction_payload.spec (data : Slice Std.U8) :
    eip8141.decode_transaction_payload data ⦃ res =>
      ∀ p, res = .Ok p →
        TxPayloadBounded p ∧
        serialize transactionPayloadDesc (txPayloadToValue p) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_transaction_payload
  step as ⟨ bemp, hbemp ⟩
  spec_split
  · simp only [WP.spec_ok]; intro _ h; cases h
  · have hge1 : 1 ≤ data.val.length := by
      have hne : ¬ (data.length = 0) := by simp_all
      have hlen_eq : data.length = data.val.length := rfl
      omega
    step as ⟨ sel, hsel ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hsel1 : sel.val = 1 := by
        have : sel = eip8141.UNION_SELECTOR_BASIC := by scalar_tac
        simp [this, eip8141.UNION_SELECTOR_BASIC]
      step as ⟨ tailSlice, htail_val, htail_len ⟩
      step with decode_basic_tx_payload.spec tailSlice as ⟨ r, hr ⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok inner =>
        rcases hr inner rfl with ⟨ hpb, hser ⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        intro p heq; cases heq
        refine ⟨ hpb, ?_ ⟩
        unfold serialize transactionPayloadDesc txPayloadToValue
        simp [lookupOption, checkSelector, minSelector, maxSelector, Bind.bind, Except.bind, Functor.map, Except.map, hser]
        have h1 : (#[1] : Bytes) = sliceBytes data 0 1 := by
          rw [sliceBytes_singleton data (by omega), ← hsel, hsel1]; rfl
        have htail_b : bytes tailSlice.val = sliceBytes data 1 data.val.length := by
          rw [htail_val, sliceBytes_drop data hge1]
        rw [h1, htail_b, sliceBytes_append data (by omega) hge1, sliceBytes_full]; rfl

private theorem decode_transaction_loop_aux.spec
    (proofs_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize) (hv : ValidVarOffsets proofs_slice offs.val) :
    ∀ (d : Nat) (acc : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
      (hi : i.val ≤ offs.val.length) (hd : offs.val.length - i.val = d)
    (hacc : acc.val.length = i.val)
    (hb_acc : ∀ pr ∈ acc.val, pr.val.length < 2 ^ 32)
    (hser_acc : ∀ k (hk : k < i.val),
      serialize progressiveByteListDesc (byteListToValue (acc.val[k]'(by omega))) =
        .ok (sliceBytes proofs_slice (offs.val[k]'(by omega)).val (offsetEnd proofs_slice offs.val k))) ,
    eip8141.decode_transaction_loop proofs_slice offs acc i ⦃ res =>
      res.val.length = offs.val.length ∧
      (∀ pr ∈ res.val, pr.val.length < 2 ^ 32) ∧
      ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
        serialize progressiveByteListDesc (byteListToValue (res.val[k]'hk')) =
          .ok (sliceBytes proofs_slice (offs.val[k]'hk).val (offsetEnd proofs_slice offs.val k)) ⦄ := by
  intro d
  induction d with
  | zero =>
    intro acc i hi hd hacc hb_acc hser_acc
    unfold eip8141.decode_transaction_loop
    dsimp only
    spec_split
    · scalar_tac
    · simp only [WP.spec_ok]
      have hdone : i.val = offs.val.length := by omega
      exact ⟨ by omega, hb_acc, fun k hk _ => hser_acc k (by omega) ⟩
  | succ d ih =>
    intro acc i hi hd hacc hb_acc hser_acc
    unfold eip8141.decode_transaction_loop
    dsimp only
    spec_split
    · have hilt : i.val < offs.val.length := by scalar_tac
      step as ⟨ startOff, hstart ⟩
      step as ⟨ i1, hi1 ⟩
      have hstart_le : startOff.val ≤ proofs_slice.val.length := by
        rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, _ ⟩ ⟩
        · simp [hnil] at hilt
        · rw [hstart]; exact (heach i.val hilt).1
      step with (show (if i1 < alloc.vec.Vec.len offs
          then offs.index_usize i1
          else ok (Slice.len proofs_slice)) ⦃ endOff =>
            endOff.val = offsetEnd proofs_slice offs.val i.val ∧
            startOff.val ≤ endOff.val ∧ endOff.val ≤ proofs_slice.val.length ⦄ by
        spec_split
        · have hi1lt : i.val + 1 < offs.val.length := by scalar_tac
          step as ⟨ eo, heo ⟩
          rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, hmono ⟩ ⟩
          · simp [hnil] at hi1lt
          · refine ⟨ by simp [offsetEnd, hi1lt, heo, hi1], ?_, ?_ ⟩
            · rw [hstart, heo]; simpa [hi1] using hmono i.val hi1lt
            · rw [heo]; simpa [hi1] using (heach (i.val + 1) hi1lt).1
        · simp only [WP.spec_ok]
          have hnotlt : ¬ (i.val + 1 < offs.val.length) := by scalar_tac
          exact ⟨ by simp [offsetEnd, hnotlt, Slice.len], hstart_le, le_refl _ ⟩)
        as ⟨ endOff, hend_val, hse, hel ⟩
      step as ⟨ itemSlice, hitem_val, hitem_len ⟩
      step with copy_bytes.spec itemSlice as ⟨ pr, hpr ⟩
      have hpush_max : acc.val.length < UScalar.max .Usize := by
        have := offs.property; scalar_tac
      step as ⟨ acc1, hacc1 ⟩
      have hpr_lt : pr.val.length < 2 ^ 32 := by
        have := hv.1
        rw [hpr, hitem_val, List.slice, List.length_take, List.length_drop]; omega
      apply ih acc1 i1 (by scalar_tac) (by omega)
        (by rw [hacc1]; simp [hacc, hi1])
      · intro x hx
        rw [hacc1, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hb_acc x hx
        · exact hpr_lt
      · intro k hk
        by_cases hki : k < i.val
        · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
            have hq : acc1.val[k]? = acc.val[k]? := by
              rw [hacc1, List.getElem?_append_left (by omega)]
            rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
            exact Option.some.inj hq
          rw [hget]; exact hser_acc k hki
        · have hkeq : k = i.val := by omega
          subst hkeq
          have hget : ∀ h, acc1.val[i.val]'h = pr := fun h => by
            have hq : acc1.val[i.val]? = some pr := by
              rw [hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
            rw [List.getElem?_eq_getElem h] at hq
            exact Option.some.inj hq
          rw [hget, serialize_progressiveByteList pr hpr_lt, hpr, hitem_val]
          simp [sliceBytes, hstart, hend_val]
    · simp only [WP.spec_ok]
      have hdone : i.val = offs.val.length := by scalar_tac
      exact ⟨ by omega, hb_acc, fun k hk _ => hser_acc k (by omega) ⟩

private theorem decode_transaction_loop.spec
    (proofs_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize)
    (acc : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
    (hv : ValidVarOffsets proofs_slice offs.val) (hi : i.val ≤ offs.val.length)
    (hacc : acc.val.length = i.val)
    (hb_acc : ∀ pr ∈ acc.val, pr.val.length < 2 ^ 32)
    (hser_acc : ∀ k (hk : k < i.val),
      serialize progressiveByteListDesc (byteListToValue (acc.val[k]'(by omega))) =
        .ok (sliceBytes proofs_slice (offs.val[k]'(by omega)).val (offsetEnd proofs_slice offs.val k))) :
    eip8141.decode_transaction_loop proofs_slice offs acc i ⦃ res =>
      res.val.length = offs.val.length ∧
      (∀ pr ∈ res.val, pr.val.length < 2 ^ 32) ∧
      ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
        serialize progressiveByteListDesc (byteListToValue (res.val[k]'hk')) =
          .ok (sliceBytes proofs_slice (offs.val[k]'hk).val (offsetEnd proofs_slice offs.val k)) ⦄ :=
  decode_transaction_loop_aux.spec proofs_slice offs hv (offs.val.length - i.val) acc i hi rfl hacc hb_acc hser_acc

/-- **Canonical decoding soundness for EIP-8141 `Transaction`.** -/
theorem decode_transaction.spec (data : Slice Std.U8) :
    eip8141.decode_transaction data ⦃ res =>
      ∀ tx, res = .Ok tx →
        TransactionBounded tx ∧
        serialize transactionDesc (transactionToValue tx) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_transaction
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hge8 : 8 ≤ data.val.length := by scalar_tac
      step with read_u32_le.spec data 0#usize (by scalar_tac) as ⟨ o_pay, _, ho_pay_b ⟩
      step with read_u32_le.spec data 4#usize (by scalar_tac) as ⟨ o_prf, _, ho_prf_b ⟩
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · spec_split
          · simp only [WP.spec_ok]; intro _ h; cases h
          · have ho8 : o_pay.val = 8 := by scalar_tac
            have hle1 : 8 ≤ o_prf.val := by scalar_tac
            have hle2 : o_prf.val ≤ data.val.length := by scalar_tac
            step as ⟨ paySlice, hpay_val, hpay_len ⟩
            step with decode_transaction_payload.spec paySlice as ⟨ rp, hrp ⟩
            cases rp with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            | Ok pay =>
              rcases hrp pay rfl with ⟨ hpb, hpay_ser ⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              step as ⟨ prfSlice, hprf_val, hprf_len ⟩
              step with decode_var_list_offsets.spec prfSlice as ⟨ rpo, hrpo ⟩
              cases rpo with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              | Ok poffs =>
                have hpv : ValidVarOffsets prfSlice poffs.val := hrpo poffs rfl
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                step with decode_transaction_loop.spec prfSlice poffs
                  (alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) (alloc.vec.Vec.len poffs))
                  0#usize hpv (by scalar_tac)
                  (by simp [alloc.vec.Vec.with_capacity])
                  (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h)
                  (fun k hk => by have : (0#usize).val = 0 := rfl; omega)
                  as ⟨ proofs, hplen, hpeach, hpser_each ⟩
                intro tx heq; cases heq
                have hpl_b : proofs.val.length < 2 ^ 30 := by
                  have := validVarOffsets_len_lt prfSlice poffs.val hpv; omega
                refine ⟨ ⟨ hpb, hpl_b, hpeach ⟩, ?_ ⟩
                have hpay_ser' : serialize transactionPayloadDesc (txPayloadToValue pay) =
                    .ok (sliceBytes data 8 o_prf.val) := by
                  simpa [hpay_val, ho8, sliceBytes] using hpay_ser
                have hprf_ser : serialize (.progressiveList progressiveByteListDesc none)
                    (.seq (proofs.val.map byteListToValue)) =
                    .ok (sliceBytes data o_prf.val data.val.length) := by
                  have h := serialize_progressiveVarList_of_offsets progressiveByteListDesc (by decide)
                    prfSlice poffs.val hpv (proofs.val.map byteListToValue) (by simp [hplen])
                    (fun k hk => by simpa using hpser_each k hk (by omega))
                  simpa [hprf_val, sliceBytes_drop data hle2] using h
                unfold serialize transactionDesc transactionToValue
                simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                  hpay_ser', hprf_ser, Bind.bind, Except.bind, pure, Except.pure]
                have hfix : (List.map Desc.isFixed
                    [transactionPayloadDesc, .progressiveList progressiveByteListDesc none]) =
                    [false, false] := by decide
                rw [hfix]
                simp only [assemble, List.zipWith_cons_cons, List.zipWith_nil_left,
                  headWidth_cons, headWidth_nil, bodyWidth_cons_variable, bodyWidth_nil,
                  headOf_cons_variable, headOf_nil, bodiesOf_cons_variable, bodiesOf_nil,
                  Bool.false_eq_true, ↓reduceIte, bytesPerOffset,
                  sliceBytes_size data hle1 hle2,
                  sliceBytes_size data hle2 (le_refl _),
                  _root_.Array.append_empty, _root_.Array.empty_append, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]
                have hnot : ¬ (8 + (o_prf.val - 8 + (data.val.length - o_prf.val)) ≥ 2 ^ (8 * 4)) := by omega
                simp only [hnot, ↓reduceIte, pure, Except.pure]
                have ho1 : uintBytes 4 8 = sliceBytes data 0 4 := by simpa [ho8] using ho_pay_b
                have ho2 : uintBytes 4 (8 + (o_prf.val - 8)) = sliceBytes data 4 8 := by
                  rw [show 8 + (o_prf.val - 8) = o_prf.val by omega]; exact ho_prf_b
                rw [ho1, ho2]
                simp only [← _root_.Array.append_assoc,
                  sliceBytes_append data (by omega : 0 ≤ 4) (by omega : 4 ≤ 8),
                  sliceBytes_append data (by omega : 0 ≤ 8) hle1,
                  sliceBytes_append data (by omega : 0 ≤ o_prf.val) hle2,
                  sliceBytes_full]

/-! ## EIP-8141 Receipt Decoders -/

private theorem decode_log.spec (data : Slice Std.U8) :
    eip8141.decode_log data ⦃ res =>
      ∀ l, res = .Ok l →
        LogBounded l ∧
        serialize logDesc (logToValue l) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_log
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hge28 : 28 ≤ data.val.length := by scalar_tac
      step with read_u32_le.spec data 20#usize (by scalar_tac) as ⟨ o_top, _, ho_top_b ⟩
      step with read_u32_le.spec data 24#usize (by scalar_tac) as ⟨ o_dat, _, ho_dat_b ⟩
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · spec_split
          · simp only [WP.spec_ok]; intro _ h; cases h
          · have ho28 : o_top.val = 28 := by scalar_tac
            have hle1 : 28 ≤ o_dat.val := by scalar_tac
            have hle2 : o_dat.val ≤ data.val.length := by scalar_tac
            step with read_bytes20.spec data 0#usize (by scalar_tac) as ⟨ addr, haddr ⟩
            step as ⟨ topSlice, htop_val, htop_len ⟩
            step with decode_bytes32_list_some.spec topSlice eip8141.MAX_TOPICS_PER_LOG as ⟨ rt, hrt ⟩
            cases rt with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            | Ok topics =>
              rcases hrt topics rfl with ⟨ htop_le, _, _, htop_ser ⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              step as ⟨ datSlice, hdat_val, hdat_len ⟩
              step with copy_bytes.spec datSlice as ⟨ ldat, hldat ⟩
              intro l heq; cases heq
              have hldat_lt : ldat.val.length < 2 ^ 32 := by
                rw [hldat, hdat_val, List.length_drop]; omega
              have htop_le4 : topics.val.length ≤ 4 := by
                simpa [eip8141.MAX_TOPICS_PER_LOG] using htop_le
              refine ⟨ ⟨ htop_le4, hldat_lt ⟩, ?_ ⟩
              have haddr_ser : serialize executionAddressDesc (.bytes (bytes addr.val)) =
                  .ok (sliceBytes data 0 20) := by
                rw [serialize_byteVector20, haddr]
              have htop_ser' : serialize (.list bytes32Desc 4)
                  (.seq (topics.val.map fun t => .bytes (bytes t.val))) =
                  .ok (sliceBytes data 28 o_dat.val) := by
                simpa [eip8141.MAX_TOPICS_PER_LOG, htop_val, ho28, sliceBytes] using htop_ser
              have hdat_ser : serialize progressiveByteListDesc (byteListToValue ldat) =
                  .ok (sliceBytes data o_dat.val data.val.length) := by
                rw [serialize_progressiveByteList ldat hldat_lt, hldat, hdat_val, sliceBytes_drop data hle2]
              unfold serialize logDesc logToValue
              simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                haddr_ser, htop_ser', hdat_ser, Bind.bind, Except.bind, pure, Except.pure]
              have hfix : (List.map Desc.isFixed
                  [executionAddressDesc, .list bytes32Desc 4, progressiveByteListDesc]) =
                  [true, false, false] := by decide
              rw [hfix]
              simp only [assemble, List.zipWith_cons_cons, List.zipWith_nil_left,
                headWidth_cons, headWidth_nil, bodyWidth_cons_inline, bodyWidth_cons_variable, bodyWidth_nil,
                headOf_cons_inline, headOf_cons_variable, headOf_nil,
                bodiesOf_cons_inline, bodiesOf_cons_variable, bodiesOf_nil,
                ↓reduceIte, Bool.false_eq_true, bytesPerOffset,
                sliceBytes_size data (by omega : 0 ≤ 20) (by omega),
                sliceBytes_size data hle1 hle2,
                sliceBytes_size data hle2 (le_refl _),
                _root_.Array.append_empty, _root_.Array.empty_append, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]
              have hnot : ¬ (28 + (o_dat.val - 28 + (data.val.length - o_dat.val)) ≥ 2 ^ (8 * 4)) := by omega
              simp only [hnot, ↓reduceIte, pure, Except.pure]
              have ho1 : uintBytes 4 28 = sliceBytes data 20 24 := by simpa [ho28] using ho_top_b
              have ho2 : uintBytes 4 (28 + (o_dat.val - 28)) = sliceBytes data 24 28 := by
                rw [show 28 + (o_dat.val - 28) = o_dat.val by omega]; exact ho_dat_b
              rw [ho1, ho2]
              simp only [← _root_.Array.append_assoc,
                sliceBytes_append data (by omega : 0 ≤ 20) (by omega : 20 ≤ 24),
                sliceBytes_append data (by omega : 0 ≤ 24) (by omega : 24 ≤ 28),
                sliceBytes_append data (by omega : 0 ≤ 28) hle1,
                sliceBytes_append data (by omega : 0 ≤ o_dat.val) hle2,
                sliceBytes_full]

private theorem decode_basic_frame_receipt_loop_aux.spec
    (logs_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize) (hv : ValidVarOffsets logs_slice offs.val) :
    ∀ (d : Nat) (acc : alloc.vec.Vec eip8141.Log) (i : Std.Usize) (err : Option merkle40.Merkle40Error)
      (hi : i.val ≤ offs.val.length) (hd : offs.val.length - i.val = d)
      (hinv : err = none →
      acc.val.length = i.val ∧
      (∀ l ∈ acc.val, LogBounded l) ∧
      ∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        serialize logDesc (logToValue (acc.val[k]'hk')) =
          .ok (sliceBytes logs_slice (offs.val[k]'(by omega)).val (offsetEnd logs_slice offs.val k))) ,
    eip8141.decode_basic_frame_receipt_loop logs_slice offs acc i err ⦃ res err' =>
      err' = none →
        res.val.length = offs.val.length ∧
        (∀ l ∈ res.val, LogBounded l) ∧
        ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
          serialize logDesc (logToValue (res.val[k]'hk')) =
            .ok (sliceBytes logs_slice (offs.val[k]'hk).val (offsetEnd logs_slice offs.val k)) ⦄ := by
  intro d
  induction d with
  | zero =>
    intro acc i err hi hd hinv
    unfold eip8141.decode_basic_frame_receipt_loop
    dsimp only
    spec_split
    · scalar_tac
    · simp only [WP.spec_ok]
      intro herr
      have hdone : i.val = offs.val.length := by omega
      rcases hinv herr with ⟨ hacc, hb_all, hser_all ⟩
      exact ⟨ by omega, hb_all, fun k hk hk' => hser_all k (by omega) hk' ⟩
  | succ d ih =>
    intro acc i err hi hd hinv
    unfold eip8141.decode_basic_frame_receipt_loop
    dsimp only
    spec_split
    · cases err with
      | some e =>
        simp [core.option.Option.is_none]
      | none =>
        simp [core.option.Option.is_none]
        have hilt : i.val < offs.val.length := by scalar_tac
        rcases hinv rfl with ⟨ hacc, hlb_acc, hser_acc ⟩
        step as ⟨ startOff, hstart ⟩
        step as ⟨ i1, hi1 ⟩
        have hstart_le : startOff.val ≤ logs_slice.val.length := by
          rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, _ ⟩ ⟩
          · simp [hnil] at hilt
          · rw [hstart]; exact (heach i.val hilt).1
        step with (show (if i1.val < offs.val.length
            then offs.index_usize i1
            else ok (Slice.len logs_slice)) ⦃ endOff =>
              endOff.val = offsetEnd logs_slice offs.val i.val ∧
              startOff.val ≤ endOff.val ∧ endOff.val ≤ logs_slice.val.length ⦄ by
          split
          · rename_i hlt_i1
            have hi1lt : i.val + 1 < offs.val.length := by omega
            step as ⟨ eo, heo ⟩
            rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, hmono ⟩ ⟩
            · simp [hnil] at hi1lt
            · refine ⟨ by simp [offsetEnd, hi1lt, heo, hi1], ?_, ?_ ⟩
              · rw [hstart, heo]; simpa [hi1] using hmono i.val hi1lt
              · rw [heo]; simpa [hi1] using (heach (i.val + 1) hi1lt).1
          · rename_i hge_i1
            simp only [WP.spec_ok]
            have hnotlt : ¬ (i.val + 1 < offs.val.length) := by omega
            exact ⟨ by simp [offsetEnd, hnotlt, Slice.len], hstart_le, le_refl _ ⟩)
          as ⟨ endOff, hend_val, hse, hel ⟩
        step as ⟨ itemSlice, hitem_val, hitem_len ⟩
        step with decode_log.spec itemSlice as ⟨ rl, hrl ⟩
        cases rl with
        | Err e =>
          simp only [bind_ok]
          apply ih acc i1 (some e) (by scalar_tac) (by omega)
            (fun h => by cases h)
        | Ok lg =>
          dsimp only
          rcases hrl lg rfl with ⟨ hlgb, hlg_ser ⟩
          have hpush_max : acc.val.length < UScalar.max .Usize := by
            have := offs.property; scalar_tac
          step as ⟨ acc1, hacc1 ⟩
          apply ih acc1 i1 none (by scalar_tac) (by omega)
          intro _
          have hacc1_len : acc1.val.length = i1.val := by rw [hacc1]; simp [hacc, hi1]
          refine ⟨ hacc1_len, ?_, ?_ ⟩
          · intro x hx
            rw [hacc1, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hlb_acc x hx
            · exact hlgb
          · intro k hk hk'
            by_cases hki : k < i.val
            · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
                have hq : acc1.val[k]? = acc.val[k]? := by
                  rw [hacc1, List.getElem?_append_left (by omega)]
                rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hget]; exact hser_acc k hki (by omega)
            · have hkeq : k = i.val := by omega
              subst hkeq
              have hget : ∀ h, acc1.val[i.val]'h = lg := fun h => by
                have hq : acc1.val[i.val]? = some lg := by
                  rw [hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
                rw [List.getElem?_eq_getElem h] at hq
                exact Option.some.inj hq
              rw [hget, hlg_ser, hitem_val]
              simp [sliceBytes, hstart, hend_val]
    · simp only [WP.spec_ok]
      intro herr
      have hdone : i.val = offs.val.length := by scalar_tac
      rcases hinv herr with ⟨ hacc, hb_all, hser_all ⟩
      exact ⟨ by omega, hb_all, fun k hk hk' => hser_all k (by omega) hk' ⟩

private theorem decode_basic_frame_receipt_loop.spec
    (logs_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize)
    (acc : alloc.vec.Vec eip8141.Log) (i : Std.Usize) (err : Option merkle40.Merkle40Error)
    (hv : ValidVarOffsets logs_slice offs.val) (hi : i.val ≤ offs.val.length)
    (hinv : err = none →
      acc.val.length = i.val ∧
      (∀ l ∈ acc.val, LogBounded l) ∧
      ∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        serialize logDesc (logToValue (acc.val[k]'hk')) =
          .ok (sliceBytes logs_slice (offs.val[k]'(by omega)).val (offsetEnd logs_slice offs.val k))) :
    eip8141.decode_basic_frame_receipt_loop logs_slice offs acc i err ⦃ res err' =>
      err' = none →
        res.val.length = offs.val.length ∧
        (∀ l ∈ res.val, LogBounded l) ∧
        ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
          serialize logDesc (logToValue (res.val[k]'hk')) =
            .ok (sliceBytes logs_slice (offs.val[k]'hk).val (offsetEnd logs_slice offs.val k)) ⦄ :=
  decode_basic_frame_receipt_loop_aux.spec logs_slice offs hv (offs.val.length - i.val) acc i err hi rfl hinv

private theorem decode_basic_frame_receipt.spec (data : Slice Std.U8) :
    eip8141.decode_basic_frame_receipt data ⦃ res =>
      ∀ rec, res = .Ok rec →
        BasicFrameReceiptBounded rec ∧
        serialize basicFrameReceiptDesc (basicFrameReceiptToValue rec) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_basic_frame_receipt
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hge21 : 21 ≤ data.val.length := by scalar_tac
      step with read_u32_le.spec data 17#usize (by scalar_tac) as ⟨ o_logs, _, ho_logs_b ⟩
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · have ho21 : o_logs.val = 21 := by scalar_tac
        spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · step as ⟨ status, hstatus ⟩
          step with read_u64_le.spec data 1#usize (by scalar_tac) as ⟨ gexec, _, hgexec ⟩
          step with read_u64_le.spec data 9#usize (by scalar_tac) as ⟨ gstate, _, hgstate ⟩
          step as ⟨ logsSlice, hlogs_val, hlogs_len ⟩
          step with decode_var_list_offsets.spec logsSlice as ⟨ rlo, hrlo ⟩
          cases rlo with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          | Ok loffs =>
            have hlv : ValidVarOffsets logsSlice loffs.val := hrlo loffs rfl
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with MIN_LOG_ITEM.spec as ⟨ minItem, hminItem ⟩
            step with list_capacity.spec _ _ minItem (by omega) as ⟨ cap, _ ⟩
            step with decode_basic_frame_receipt_loop.spec logsSlice loffs
              (alloc.vec.Vec.with_capacity eip8141.Log cap) 0#usize none
              hlv (by scalar_tac)
              (fun _ => ⟨ by simp [alloc.vec.Vec.with_capacity], fun _ h => by simp [alloc.vec.Vec.with_capacity] at h,
                fun k hk _ => by have : (0#usize).val = 0 := rfl; omega ⟩)
              as ⟨ logs, err, hlloop ⟩
            cases err with
            | some e =>
              simp only [WP.spec_ok]; intro _ h; cases h
            | none =>
              rcases hlloop rfl with ⟨ hllen, hleach, hlser_each ⟩
              simp only [WP.spec_ok]
              intro rec heq; cases heq
              have hl_b : logs.val.length < 2 ^ 30 := by
                have := validVarOffsets_len_lt logsSlice loffs.val hlv; omega
              refine ⟨ ⟨ hl_b, hleach ⟩, ?_ ⟩
              have hgas_ser : serialize frameGasAmountsDesc
                  (frameGasAmountsToValue { execution := gexec, state := gstate }) =
                  .ok (sliceBytes data 1 17) := by
                unfold serialize frameGasAmountsDesc frameGasAmountsToValue
                have hfix2 : List.map Desc.isFixed [.uint 8, .uint 8] = [true, true] := by decide
                simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                  hgexec, hgstate, Bind.bind, Except.bind, pure, Except.pure, hfix2, assemble,
                  List.zipWith_cons_cons, List.zipWith_nil_left, headWidth_cons, headWidth_nil,
                  bodyWidth_cons_inline, bodyWidth_nil, headOf_cons_inline, headOf_nil,
                  bodiesOf_cons_inline, bodiesOf_nil, ↓reduceIte,
                  sliceBytes_size data (by omega : 1 ≤ 9) (by omega),
                  sliceBytes_size data (by omega : 9 ≤ 17) (by omega),
                  bytesPerOffset, _root_.Array.append_empty, _root_.Array.empty_append]
                simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.add_zero,
                  show ¬ (16 ≥ 4294967296) by decide, ↓reduceIte, pure, Except.pure]
                rw [sliceBytes_append data (by omega) (by omega)]
              have hlogs_ser : serialize (.progressiveList logDesc none)
                  (.seq (logs.val.map logToValue)) =
                  .ok (sliceBytes data 21 data.val.length) := by
                have h := serialize_progressiveVarList_of_offsets logDesc (by decide) logsSlice loffs.val hlv
                  (logs.val.map logToValue) (by simp [hllen])
                  (fun k hk => by simpa using hlser_each k hk (by omega))
                simpa [hlogs_val, ho21, sliceBytes_drop data hge21] using h
              have hstat_b : #[UInt8.ofNat status.val] = sliceBytes data 0 1 := by
                rw [sliceBytes_singleton data (by omega), hstatus]
              unfold serialize basicFrameReceiptDesc basicFrameReceiptToValue
              simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                serialize_u8, hstat_b, hgas_ser, hlogs_ser,
                Bind.bind, Except.bind, pure, Except.pure]
              have hfix : (List.map Desc.isFixed
                  [.uint 1, frameGasAmountsDesc, .progressiveList logDesc none]) =
                  [true, true, false] := by decide
              rw [hfix]
              simp only [assemble, List.zipWith_cons_cons, List.zipWith_nil_left,
                headWidth_cons, headWidth_nil, bodyWidth_cons_inline, bodyWidth_cons_variable, bodyWidth_nil,
                headOf_cons_inline, headOf_cons_variable, headOf_nil,
                bodiesOf_cons_inline, bodiesOf_cons_variable, bodiesOf_nil,
                ↓reduceIte, Bool.false_eq_true, bytesPerOffset,
                sliceBytes_size data (by omega : 0 ≤ 1) (by omega),
                sliceBytes_size data (by omega : 1 ≤ 17) (by omega),
                sliceBytes_size data hge21 (le_refl _),
                _root_.Array.append_empty, _root_.Array.empty_append, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]
              have hnot : ¬ (21 + (data.val.length - 21) ≥ 2 ^ (8 * 4)) := by omega
              simp only [hnot, ↓reduceIte, pure, Except.pure]
              have ho1 : uintBytes 4 21 = sliceBytes data 17 21 := by simpa [ho21] using ho_logs_b
              rw [ho1]
              simp only [← _root_.Array.append_assoc,
                sliceBytes_append data (by omega : 0 ≤ 1) (by omega : 1 ≤ 17),
                sliceBytes_append data (by omega : 0 ≤ 17) (by omega : 17 ≤ 21),
                sliceBytes_append data (by omega : 0 ≤ 21) hge21,
                sliceBytes_full]

private theorem decode_frame_receipt.spec (data : Slice Std.U8) :
    eip8141.decode_frame_receipt data ⦃ res =>
      ∀ fr, res = .Ok fr →
        FrameReceiptBounded fr ∧
        serialize frameReceiptDesc (frameReceiptToValue fr) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_frame_receipt
  step as ⟨ bemp, hbemp ⟩
  spec_split
  · simp only [WP.spec_ok]; intro _ h; cases h
  · have hge1 : 1 ≤ data.val.length := by
      have hne : ¬ (data.length = 0) := by simp_all
      have hlen_eq : data.length = data.val.length := rfl
      omega
    step as ⟨ sel, hsel ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hsel1 : sel.val = 1 := by
        have : sel = eip8141.UNION_SELECTOR_BASIC := by scalar_tac
        simp [this, eip8141.UNION_SELECTOR_BASIC]
      step as ⟨ tailSlice, htail_val, htail_len ⟩
      step with decode_basic_frame_receipt.spec tailSlice as ⟨ r, hr ⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok inner =>
        rcases hr inner rfl with ⟨ hfrb, hser ⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        intro fr heq; cases heq
        refine ⟨ hfrb, ?_ ⟩
        unfold serialize frameReceiptDesc frameReceiptToValue
        simp [lookupOption, checkSelector, minSelector, maxSelector, Bind.bind, Except.bind, Functor.map, Except.map, hser]
        have h1 : (#[1] : Bytes) = sliceBytes data 0 1 := by
          rw [sliceBytes_singleton data (by omega), ← hsel, hsel1]; rfl
        have htail_b : bytes tailSlice.val = sliceBytes data 1 data.val.length := by
          rw [htail_val, sliceBytes_drop data hge1]
        rw [h1, htail_b, sliceBytes_append data (by omega) hge1, sliceBytes_full]; rfl

private theorem decode_frame_tx_receipt_loop_aux.spec
    (rec_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize) (hv : ValidVarOffsets rec_slice offs.val) :
    ∀ (d : Nat) (acc : alloc.vec.Vec eip8141.FrameReceipt) (i : Std.Usize) (err : Option merkle40.Merkle40Error)
      (hi : i.val ≤ offs.val.length) (hd : offs.val.length - i.val = d)
      (hinv : err = none →
      acc.val.length = i.val ∧
      (∀ fr ∈ acc.val, FrameReceiptBounded fr) ∧
      ∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        serialize frameReceiptDesc (frameReceiptToValue (acc.val[k]'hk')) =
          .ok (sliceBytes rec_slice (offs.val[k]'(by omega)).val (offsetEnd rec_slice offs.val k))) ,
    eip8141.decode_frame_tx_receipt_loop rec_slice offs acc i err ⦃ res err' =>
      err' = none →
        res.val.length = offs.val.length ∧
        (∀ fr ∈ res.val, FrameReceiptBounded fr) ∧
        ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
          serialize frameReceiptDesc (frameReceiptToValue (res.val[k]'hk')) =
            .ok (sliceBytes rec_slice (offs.val[k]'hk).val (offsetEnd rec_slice offs.val k)) ⦄ := by
  intro d
  induction d with
  | zero =>
    intro acc i err hi hd hinv
    unfold eip8141.decode_frame_tx_receipt_loop
    dsimp only
    spec_split
    · scalar_tac
    · simp only [WP.spec_ok]
      intro herr
      have hdone : i.val = offs.val.length := by omega
      rcases hinv herr with ⟨ hacc, hb_all, hser_all ⟩
      exact ⟨ by omega, hb_all, fun k hk hk' => hser_all k (by omega) hk' ⟩
  | succ d ih =>
    intro acc i err hi hd hinv
    unfold eip8141.decode_frame_tx_receipt_loop
    dsimp only
    spec_split
    · cases err with
      | some e =>
        simp [core.option.Option.is_none]
      | none =>
        simp [core.option.Option.is_none]
        have hilt : i.val < offs.val.length := by scalar_tac
        rcases hinv rfl with ⟨ hacc, hfb_acc, hser_acc ⟩
        step as ⟨ startOff, hstart ⟩
        step as ⟨ i1, hi1 ⟩
        have hstart_le : startOff.val ≤ rec_slice.val.length := by
          rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, _ ⟩ ⟩
          · simp [hnil] at hilt
          · rw [hstart]; exact (heach i.val hilt).1
        step with (show (if i1.val < offs.val.length
            then offs.index_usize i1
            else ok (Slice.len rec_slice)) ⦃ endOff =>
              endOff.val = offsetEnd rec_slice offs.val i.val ∧
              startOff.val ≤ endOff.val ∧ endOff.val ≤ rec_slice.val.length ⦄ by
          split
          · rename_i hlt_i1
            have hi1lt : i.val + 1 < offs.val.length := by omega
            step as ⟨ eo, heo ⟩
            rcases hv with ⟨ _, ⟨ _, hnil ⟩ | ⟨ _, _, _, heach, hmono ⟩ ⟩
            · simp [hnil] at hi1lt
            · refine ⟨ by simp [offsetEnd, hi1lt, heo, hi1], ?_, ?_ ⟩
              · rw [hstart, heo]; simpa [hi1] using hmono i.val hi1lt
              · rw [heo]; simpa [hi1] using (heach (i.val + 1) hi1lt).1
          · rename_i hge_i1
            simp only [WP.spec_ok]
            have hnotlt : ¬ (i.val + 1 < offs.val.length) := by omega
            exact ⟨ by simp [offsetEnd, hnotlt, Slice.len], hstart_le, le_refl _ ⟩)
          as ⟨ endOff, hend_val, hse, hel ⟩
        step as ⟨ itemSlice, hitem_val, hitem_len ⟩
        step with decode_frame_receipt.spec itemSlice as ⟨ rr, hrr ⟩
        cases rr with
        | Err e =>
          simp only [bind_ok]
          apply ih acc i1 (some e) (by scalar_tac) (by omega)
            (fun h => by cases h)
        | Ok fr =>
          dsimp only
          rcases hrr fr rfl with ⟨ hfrb, hfr_ser ⟩
          have hpush_max : acc.val.length < UScalar.max .Usize := by
            have := offs.property; scalar_tac
          step as ⟨ acc1, hacc1 ⟩
          apply ih acc1 i1 none (by scalar_tac) (by omega)
          intro _
          have hacc1_len : acc1.val.length = i1.val := by rw [hacc1]; simp [hacc, hi1]
          refine ⟨ hacc1_len, ?_, ?_ ⟩
          · intro x hx
            rw [hacc1, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hfb_acc x hx
            · exact hfrb
          · intro k hk hk'
            by_cases hki : k < i.val
            · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
                have hq : acc1.val[k]? = acc.val[k]? := by
                  rw [hacc1, List.getElem?_append_left (by omega)]
                rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hget]; exact hser_acc k hki (by omega)
            · have hkeq : k = i.val := by omega
              subst hkeq
              have hget : ∀ h, acc1.val[i.val]'h = fr := fun h => by
                have hq : acc1.val[i.val]? = some fr := by
                  rw [hacc1, List.getElem?_append_right (by omega)]; simp [hacc]
                rw [List.getElem?_eq_getElem h] at hq
                exact Option.some.inj hq
              rw [hget, hfr_ser, hitem_val]
              simp [sliceBytes, hstart, hend_val]
    · simp only [WP.spec_ok]
      intro herr
      have hdone : i.val = offs.val.length := by scalar_tac
      rcases hinv herr with ⟨ hacc, hb_all, hser_all ⟩
      exact ⟨ by omega, hb_all, fun k hk hk' => hser_all k (by omega) hk' ⟩

private theorem decode_frame_tx_receipt_loop.spec
    (rec_slice : Slice Std.U8) (offs : alloc.vec.Vec Std.Usize)
    (acc : alloc.vec.Vec eip8141.FrameReceipt) (i : Std.Usize) (err : Option merkle40.Merkle40Error)
    (hv : ValidVarOffsets rec_slice offs.val) (hi : i.val ≤ offs.val.length)
    (hinv : err = none →
      acc.val.length = i.val ∧
      (∀ fr ∈ acc.val, FrameReceiptBounded fr) ∧
      ∀ k (hk : k < i.val) (hk' : k < acc.val.length),
        serialize frameReceiptDesc (frameReceiptToValue (acc.val[k]'hk')) =
          .ok (sliceBytes rec_slice (offs.val[k]'(by omega)).val (offsetEnd rec_slice offs.val k))) :
    eip8141.decode_frame_tx_receipt_loop rec_slice offs acc i err ⦃ res err' =>
      err' = none →
        res.val.length = offs.val.length ∧
        (∀ fr ∈ res.val, FrameReceiptBounded fr) ∧
        ∀ k (hk : k < offs.val.length) (hk' : k < res.val.length),
          serialize frameReceiptDesc (frameReceiptToValue (res.val[k]'hk')) =
            .ok (sliceBytes rec_slice (offs.val[k]'hk).val (offsetEnd rec_slice offs.val k)) ⦄ :=
  decode_frame_tx_receipt_loop_aux.spec rec_slice offs hv (offs.val.length - i.val) acc i err hi rfl hinv

private theorem decode_frame_tx_receipt.spec (data : Slice Std.U8) :
    eip8141.decode_frame_tx_receipt data ⦃ res =>
      ∀ rec, res = .Ok rec →
        FrameTxReceiptBounded rec ∧
        serialize frameTxReceiptDesc (frameTxReceiptToValue rec) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_frame_tx_receipt
  step with check_ssz_len.spec data as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    have hlen : data.val.length < 2 ^ 32 := hr rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hge32 : 32 ≤ data.val.length := by scalar_tac
      step with read_u32_le.spec data 28#usize (by scalar_tac) as ⟨ o_recs, _, ho_recs_b ⟩
      spec_split
      · simp only [WP.spec_ok]; intro _ h; cases h
      · have ho32 : o_recs.val = 32 := by scalar_tac
        spec_split
        · simp only [WP.spec_ok]; intro _ h; cases h
        · step with read_u64_le.spec data 0#usize (by scalar_tac) as ⟨ cgas, _, hcgas ⟩
          step with read_bytes20.spec data 8#usize (by scalar_tac) as ⟨ payer, hpayer ⟩
          step as ⟨ recsSlice, hrecs_val, hrecs_len ⟩
          step with decode_var_list_offsets.spec recsSlice as ⟨ rro, hrro ⟩
          cases rro with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          | Ok roffs =>
            have hrv : ValidVarOffsets recsSlice roffs.val := hrro roffs rfl
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with MIN_FRAME_RECEIPT_ITEM.spec as ⟨ minItem, hminItem ⟩
            step with list_capacity.spec _ _ minItem (by omega) as ⟨ cap, _ ⟩
            step with decode_frame_tx_receipt_loop.spec recsSlice roffs
              (alloc.vec.Vec.with_capacity eip8141.FrameReceipt cap) 0#usize none
              hrv (by scalar_tac)
              (fun _ => ⟨ by simp [alloc.vec.Vec.with_capacity], fun _ h => by simp [alloc.vec.Vec.with_capacity] at h,
                fun k hk _ => by have : (0#usize).val = 0 := rfl; omega ⟩)
              as ⟨ recs, err, hrloop ⟩
            cases err with
            | some e =>
              simp only [WP.spec_ok]; intro _ h; cases h
            | none =>
              rcases hrloop rfl with ⟨ hrlen, hreach, hrser_each ⟩
              simp only [WP.spec_ok]
              intro rec heq; cases heq
              have hr_b : recs.val.length < 2 ^ 30 := by
                have := validVarOffsets_len_lt recsSlice roffs.val hrv; omega
              refine ⟨ ⟨ hr_b, hreach ⟩, ?_ ⟩
              have hpayer_ser : serialize executionAddressDesc (.bytes (bytes payer.val)) =
                  .ok (sliceBytes data 8 28) := by
                rw [serialize_byteVector20, hpayer]
              have hrecs_ser : serialize (.progressiveList frameReceiptDesc none)
                  (.seq (recs.val.map frameReceiptToValue)) =
                  .ok (sliceBytes data 32 data.val.length) := by
                have h := serialize_progressiveVarList_of_offsets frameReceiptDesc (by decide) recsSlice roffs.val hrv
                  (recs.val.map frameReceiptToValue) (by simp [hrlen])
                  (fun k hk => by simpa using hrser_each k hk (by omega))
                simpa [hrecs_val, ho32, sliceBytes_drop data hge32] using h
              unfold serialize frameTxReceiptDesc frameTxReceiptToValue
              simp only [serializeStruct, serializeFields_cons, serializeFields_nil,
                hcgas, hpayer_ser, hrecs_ser,
                Bind.bind, Except.bind, pure, Except.pure]
              have hfix : (List.map Desc.isFixed
                  [.uint 8, executionAddressDesc, .progressiveList frameReceiptDesc none]) =
                  [true, true, false] := by decide
              rw [hfix]
              simp only [assemble, List.zipWith_cons_cons, List.zipWith_nil_left,
                headWidth_cons, headWidth_nil, bodyWidth_cons_inline, bodyWidth_cons_variable, bodyWidth_nil,
                headOf_cons_inline, headOf_cons_variable, headOf_nil,
                bodiesOf_cons_inline, bodiesOf_cons_variable, bodiesOf_nil,
                ↓reduceIte, Bool.false_eq_true, bytesPerOffset,
                sliceBytes_size data (by omega : 0 ≤ 8) (by omega),
                sliceBytes_size data (by omega : 8 ≤ 28) (by omega),
                sliceBytes_size data hge32 (le_refl _),
                _root_.Array.append_empty, _root_.Array.empty_append, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]
              have hnot : ¬ (32 + (data.val.length - 32) ≥ 2 ^ (8 * 4)) := by omega
              simp only [hnot, ↓reduceIte, pure, Except.pure]
              have ho1 : uintBytes 4 32 = sliceBytes data 28 32 := by simpa [ho32] using ho_recs_b
              rw [ho1]
              simp only [← _root_.Array.append_assoc,
                sliceBytes_append data (by omega : 0 ≤ 8) (by omega : 8 ≤ 28),
                sliceBytes_append data (by omega : 0 ≤ 28) (by omega : 28 ≤ 32),
                sliceBytes_append data (by omega : 0 ≤ 32) hge32,
                sliceBytes_full]

/-- **Canonical decoding soundness for EIP-8141 `Receipt`.** -/
theorem decode_receipt.spec (data : Slice Std.U8) :
    eip8141.decode_receipt data ⦃ res =>
      ∀ rec, res = .Ok rec →
        ReceiptBounded rec ∧
        serialize receiptDesc (receiptToValue rec) = .ok (bytes data.val) ⦄ := by
  unfold eip8141.decode_receipt
  step as ⟨ bemp, hbemp ⟩
  spec_split
  · simp only [WP.spec_ok]; intro _ h; cases h
  · have hge1 : 1 ≤ data.val.length := by
      have hne : ¬ (data.length = 0) := by simp_all
      have hlen_eq : data.length = data.val.length := rfl
      omega
    step as ⟨ sel, hsel ⟩
    spec_split
    · simp only [WP.spec_ok]; intro _ h; cases h
    · have hsel1 : sel.val = 1 := by
        have : sel = eip8141.UNION_SELECTOR_BASIC := by scalar_tac
        simp [this, eip8141.UNION_SELECTOR_BASIC]
      step as ⟨ tailSlice, htail_val, htail_len ⟩
      step with decode_frame_tx_receipt.spec tailSlice as ⟨ r, hr ⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok inner =>
        rcases hr inner rfl with ⟨ hrb, hser ⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        intro rec heq; cases heq
        refine ⟨ hrb, ?_ ⟩
        unfold serialize receiptDesc receiptToValue
        simp [lookupOption, checkSelector, minSelector, maxSelector, Bind.bind, Except.bind, Functor.map, Except.map, hser]
        have h1 : (#[1] : Bytes) = sliceBytes data 0 1 := by
          rw [sliceBytes_singleton data (by omega), ← hsel, hsel1]; rfl
        have htail_b : bytes tailSlice.val = sliceBytes data 1 data.val.length := by
          rw [htail_val, sliceBytes_drop data hge1]
        rw [h1, htail_b, sliceBytes_append data (by omega) hge1, sliceBytes_full]; rfl

/-! ## Schema Well-Formedness and `CommitmentSized` -/

private theorem byteList_commitmentSized (v : alloc.vec.Vec Std.U8) (hb : v.val.length < 2 ^ 32) :
    CommitmentSized progressiveByteListDesc (byteListToValue v) := by
  refine CommitmentSized.progressiveList (by simp; omega) ?_
  intro val hmem
  rcases List.mem_map.mp hmem with ⟨ b, _, rfl ⟩
  exact CommitmentSized.uint 1 b.val

private theorem frameGasAmounts_commitmentSized (g : eip8141.FrameGasAmounts) :
    CommitmentSized frameGasAmountsDesc (frameGasAmountsToValue g) := by
  refine CommitmentSized.progressiveContainer ?_
  intro pair hmem
  simp only [frameGasAmountsDesc, frameGasAmountsToValue, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> exact CommitmentSized.uint 8 _

private theorem frame_commitmentSized (f : eip8141.Frame) (hb : FrameBounded f) :
    CommitmentSized frameDesc (frameToValue f) := by
  cases f with
  | Basic inner =>
    refine CommitmentSized.compatibleUnion (option := basicFrameDesc) rfl ?_
    refine CommitmentSized.progressiveContainer ?_
    intro pair hmem
    simp only [basicFrameDesc, basicFrameToValue, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact CommitmentSized.uint 1 _
    · exact CommitmentSized.uint 1 _
    · exact CommitmentSized.byteVector 20 _
    · exact frameGasAmounts_commitmentSized _
    · exact CommitmentSized.uint 32 _
    · exact byteList_commitmentSized inner.data hb

/-- Every bounded EIP-8141 `Transaction` satisfies `CommitmentSized`. -/
theorem transactionToValue_commitmentSized (tx : eip8141.Transaction) (hb : TransactionBounded tx) :
    CommitmentSized transactionDesc (transactionToValue tx) := by
  rcases hb with ⟨ hpb, hplen, hpeach ⟩
  refine CommitmentSized.container ?_
  intro pair hmem
  simp only [transactionDesc, transactionToValue, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · cases hpay : tx.payload with
    | Basic p =>
      rw [hpay] at hpb
      rcases hpb with ⟨ hnk, hflen, hfeach, hblen ⟩
      refine CommitmentSized.compatibleUnion (option := basicFrameTxPayloadDesc) rfl ?_
      refine CommitmentSized.progressiveContainer ?_
      intro p2 hmem2
      simp only [basicFrameTxPayloadDesc, basicTxPayloadToValue,
        List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hmem2
      rcases hmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact CommitmentSized.uint 32 _
      · refine CommitmentSized.progressiveList (by simp; omega) ?_
        intro v hv
        rcases List.mem_map.mp hv with ⟨ u, _, rfl ⟩
        exact CommitmentSized.uint 32 _
      · exact CommitmentSized.uint 8 _
      · exact CommitmentSized.byteVector 20 _
      · refine CommitmentSized.progressiveList (by simp; omega) ?_
        intro v hv
        rcases List.mem_map.mp hv with ⟨ fr, hfrm, rfl ⟩
        exact frame_commitmentSized fr (hfeach fr hfrm)
      · refine CommitmentSized.progressiveContainer ?_
        intro p3 hmem3
        simp only [frameTxFeesDesc, frameTxFeesToValue,
          List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hmem3
        rcases hmem3 with rfl | rfl <;> exact CommitmentSized.uint 32 _
      · refine CommitmentSized.progressiveList (by simp; omega) ?_
        intro v hv
        rcases List.mem_map.mp hv with ⟨ b, _, rfl ⟩
        exact CommitmentSized.byteVector 32 _
  · refine CommitmentSized.progressiveList (by simp; omega) ?_
    intro v hv
    rcases List.mem_map.mp hv with ⟨ pr, hprm, rfl ⟩
    exact byteList_commitmentSized pr (hpeach pr hprm)

private theorem log_commitmentSized (l : eip8141.Log) (hb : LogBounded l) :
    CommitmentSized logDesc (logToValue l) := by
  rcases hb with ⟨ htop, hdat ⟩
  refine CommitmentSized.container ?_
  intro pair hmem
  simp only [logDesc, logToValue, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact CommitmentSized.byteVector 20 _
  · refine CommitmentSized.list (by simp; omega) ?_
    intro v hv
    rcases List.mem_map.mp hv with ⟨ t, _, rfl ⟩
    exact CommitmentSized.byteVector 32 _
  · exact byteList_commitmentSized l.data hdat

private theorem frameReceipt_commitmentSized (fr : eip8141.FrameReceipt) (hb : FrameReceiptBounded fr) :
    CommitmentSized frameReceiptDesc (frameReceiptToValue fr) := by
  cases fr with
  | Basic inner =>
    rcases hb with ⟨ hllen, hleach ⟩
    refine CommitmentSized.compatibleUnion (option := basicFrameReceiptDesc) rfl ?_
    refine CommitmentSized.progressiveContainer ?_
    intro pair hmem
    simp only [basicFrameReceiptDesc, basicFrameReceiptToValue,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact CommitmentSized.uint 1 _
    · exact frameGasAmounts_commitmentSized _
    · refine CommitmentSized.progressiveList (by simp; omega) ?_
      intro v hv
      rcases List.mem_map.mp hv with ⟨ l, hlm, rfl ⟩
      exact log_commitmentSized l (hleach l hlm)

/-- Every bounded EIP-8141 `Receipt` satisfies `CommitmentSized`. -/
theorem receiptToValue_commitmentSized (rec : eip8141.Receipt) (hb : ReceiptBounded rec) :
    CommitmentSized receiptDesc (receiptToValue rec) := by
  cases rec with
  | FrameTx inner =>
    rcases hb with ⟨ hrlen, hreach ⟩
    refine CommitmentSized.compatibleUnion (option := frameTxReceiptDesc) rfl ?_
    refine CommitmentSized.progressiveContainer ?_
    intro pair hmem
    simp only [frameTxReceiptDesc, frameTxReceiptToValue,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact CommitmentSized.uint 8 _
    · exact CommitmentSized.byteVector 20 _
    · refine CommitmentSized.progressiveList (by simp; omega) ?_
      intro v hv
      rcases List.mem_map.mp hv with ⟨ fr, hfrm, rfl ⟩
      exact frameReceipt_commitmentSized fr (hreach fr hfrm)

end Libssz.Merkle.Eip8141
