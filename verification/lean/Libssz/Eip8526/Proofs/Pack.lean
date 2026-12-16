module
public import Libssz.Eip8526.Proofs.Pair
@[expose] public section

/-!
# EIP-8526 packing: `pack_bytes_40`, `pack_bits_40`, `pack_basic_40` and the basic roots

* `pack_bytes_40` is EthLib's `packBytes40`: 40-byte chunks, the last one padded with zeros
  (`pack_groups`, one 40-byte group per chunk).
* `masked_bits` keeps the `⌈n / 8⌉` bytes of a bitfield of `n` bits and clears the bits from `n`
  on: EthLib's `packBits` of the bits. So `pack_bits_40` is `packBits40`, and a buffer shorter
  than `⌈n / 8⌉` bytes is `InvalidEncoding`. `bitsOf` reads the bits of a buffer as EthLib's
  `Value.bits` holds them.
* `pack_basic_40` puts `40 / size_of(T)` whole values in each chunk, each serialized
  little-endian, and pads the chunk with zeros (`basicNode`): EthLib's `packGroups40`, which is
  `packBasic40` for an integer type. `u64`: five to a chunk; `u128`: two, then 8 zero bytes;
  `uint256`: one, then 8 zero bytes; `u8`: forty, which is also `packBytes40` of the bytes.
* The root of a basic value is its serialization padded to 40 bytes: `hashTreeRoot8526`.

Allocation never fails (the model of `try_reserve_exact`). The whole-element packing theorems
assume that the slice has at most `usize::MAX - 40` values, which a Rust slice of nonempty values
always satisfies; with more, the index arithmetic of the last chunk would overflow.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

private theorem ceilDiv_eq (n d : Nat) (hd : 0 < d) :
    (n + d - 1) / d = if n % d = 0 then n / d else n / d + 1 := by
  have h := Nat.div_add_mod n d
  rw [show n + d - 1 = (n % d + d - 1) + d * (n / d) by omega, Nat.add_mul_div_left _ _ hd]
  split
  · rename_i h0; rw [h0, Nat.div_eq_of_lt (by omega)]; omega
  · rename_i h0
    rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by have := Nat.mod_lt n hd; omega)]
    omega

private theorem ceil_div.spec' (n d : Std.Usize) (hd : 0 < d.val) :
    merkle8526.ceil_div n d ⦃ r => r.val = (n.val + d.val - 1) / d.val ⦄ := by
  unfold merkle8526.ceil_div
  step as ⟨ b, hb ⟩
  rw [ceilDiv_eq _ _ hd]
  split
  · step as ⟨ q, hq ⟩
    rename_i hbt
    simp_all
  · rename_i hbt
    have hq1 : n.val / d.val + 1 ≤ Usize.max := by
      have hnm : n.val % d.val ≠ 0 := by
        intro h; rw [h] at hb; simp at hb; exact hbt hb
      have hd2 : 2 ≤ d.val := by
        rcases Nat.lt_or_ge d.val 2 with h | h
        · have : d.val = 1 := by omega
          rw [this] at hnm; exact absurd (Nat.mod_one _) hnm
        · exact h
      have hn0 : 0 < n.val := by
        rcases Nat.eq_zero_or_pos n.val with h0 | h0
        · simp [h0] at hnm
        · exact h0
      have : n.val / d.val < n.val := Nat.div_lt_self hn0 (by omega)
      scalar_tac
    step as ⟨ q, hq ⟩
    step as ⟨ r, hr ⟩
    simp_all

/-- The node of group `idx`: the bytes `[idx * w, idx * w + w)` of `data`, then zeros. -/
def groupNode (data : List Std.U8) (w idx : Nat) : List Std.U8 :=
  let piece := (data.drop (idx * w)).take w
  piece ++ List.replicate (40 - piece.length) 0#u8

private theorem pack_groups_inner.spec (data : Slice Std.U8) (start take : Std.Usize) (node : Node)
    (j : Std.Usize) (hst : start.val + take.val ≤ data.length) (ht : take.val ≤ 40)
    (hj : j.val ≤ take.val) :
    merkle8526.pack_groups_loop0_loop0 data start take node j ⦃ r =>
      ∀ k < 40, r.val[k]? =
        if j.val ≤ k ∧ k < take.val then data.val[start.val + k]? else node.val[k]? ⦄ := by
  unfold merkle8526.pack_groups_loop0_loop0
  spec_split
  · step as ⟨ i, hi ⟩
    step as ⟨ x, hx ⟩
    step as ⟨ a, ha ⟩
    step as ⟨ j1, hj1 ⟩
    apply WP.spec_mono (pack_groups_inner.spec data start take a j1 hst ht (by scalar_tac))
    intro r hr k hk
    rw [hr k hk, ha, Std.Array.set_val_eq]
    by_cases hkj : k = j.val
    · subst hkj
      have e : start.val + j.val = i.val := hi.symm
      have hjt : j.val < take.val := by scalar_tac
      rw [List.getElem?_set_self (by scalar_tac : j.val < node.val.length), e, hx,
        List.getElem?_eq_getElem (by scalar_tac)]
      simp [hjt]
    · rw [List.getElem?_set_ne (by omega)]
      split <;> split <;> first | rfl | (exfalso; omega)
  · simp only [WP.spec_ok]
    intro k hk
    split
    · exfalso; scalar_tac
    · rfl
termination_by take.val - j.val
decreasing_by scalar_decr_tac


private theorem zero_node_val : merkle8526.ZERO_NODE_40.val = List.replicate 40 0#u8 := by
  unfold merkle8526.ZERO_NODE_40
  simp [Std.Array.repeat_val]

private theorem try_vec_with_capacity.spec' (T : Type) (cap : Std.Usize) :
    merkle8526.try_vec_with_capacity T cap ⦃ r => r = .Ok (alloc.vec.Vec.new T) ⦄ := by
  unfold merkle8526.try_vec_with_capacity
  simp [alloc.vec.Vec.try_reserve_exact]

theorem groupNode_length (data : List Std.U8) (w idx : Nat) (hw : w ≤ 40) :
    (groupNode data w idx).length = 40 := by
  simp only [groupNode, List.length_append, List.length_replicate, List.length_take]
  omega

theorem groupNode_getElem? (data : List Std.U8) (w idx k : Nat) (hk : k < 40) :
    (groupNode data w idx)[k]? =
      if k < min w (data.length - idx * w) then data[idx * w + k]? else some 0#u8 := by
  simp only [groupNode]
  have hl : ((data.drop (idx * w)).take w).length = min w (data.length - idx * w) := by
    simp [List.length_take, List.length_drop]
  split
  · rename_i h
    rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left (by omega),
      List.getElem?_drop]
  · rename_i h
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate, hl, ite_eq_left (by omega)]

private theorem pack_groups_outer.spec (data : Slice Std.U8) (width count : Std.Usize)
    (chunks : alloc.vec.Vec Node) (idx : Std.Usize)
    (hw0 : 0 < width.val) (hw : width.val ≤ 40)
    (hcount : count.val = (data.length + width.val - 1) / width.val)
    (hidx : idx.val ≤ count.val)
    (hchunks : chunks.val.map (·.val) = (List.range idx.val).map (groupNode data.val width.val)) :
    merkle8526.pack_groups_loop0 data width count chunks idx ⦃ r =>
      r.val.map (·.val) = (List.range count.val).map (groupNode data.val width.val) ⦄ := by
  unfold merkle8526.pack_groups_loop0
  spec_split
  · rename_i hlt
    have hlt' : idx.val + 1 ≤ count.val := by scalar_tac
    have hmul : (idx.val + 1) * width.val ≤ data.length + width.val - 1 := by
      rw [hcount] at hlt'
      exact (Nat.le_div_iff_mul_le hw0).mp hlt'
    have hiw : idx.val * width.val < data.length := by
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    step as ⟨ start, hstart ⟩
    step as ⟨ rest, hrest ⟩
    have hcl : chunks.length = idx.val := by
      have := congrArg List.length hchunks; simpa using this
    split
    · rename_i hrw
      step with pack_groups_inner.spec data start rest merkle8526.ZERO_NODE_40 0#usize
        (by scalar_tac) (by scalar_tac) (by scalar_tac) as ⟨ node, hnode ⟩
      step as ⟨ chunks1, hchunks1 ⟩
      step as ⟨ idx1, hidx1 ⟩
      apply WP.spec_mono (pack_groups_outer.spec data width count chunks1 idx1 hw0 hw hcount
        (by scalar_tac) ?_)
      · intro r hr; exact hr
      · rw [hchunks1, List.map_append, hchunks, hidx1, List.range_succ, List.map_append]
        congr 1
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply List.ext_getElem?
        intro k
        by_cases hk : k < 40
        · rw [hnode k hk, groupNode_getElem? _ _ _ _ hk, zero_node_val]
          have e1 : min width.val (data.length - idx.val * width.val) = rest.val := by
            simp only [Slice.length] at *; scalar_tac
          rw [e1, hstart]
          split <;> split <;> first | rfl | (exfalso; omega) | rw [List.getElem?_replicate, ite_eq_left hk]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none]
          rw [groupNode_length _ _ _ hw]; omega
    · rename_i hrw
      step with pack_groups_inner.spec data start width merkle8526.ZERO_NODE_40 0#usize
        (by scalar_tac) (by scalar_tac) (by scalar_tac) as ⟨ node, hnode ⟩
      step as ⟨ chunks1, hchunks1 ⟩
      step as ⟨ idx1, hidx1 ⟩
      apply WP.spec_mono (pack_groups_outer.spec data width count chunks1 idx1 hw0 hw hcount
        (by scalar_tac) ?_)
      · intro r hr; exact hr
      · rw [hchunks1, List.map_append, hchunks, hidx1, List.range_succ, List.map_append]
        congr 1
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply List.ext_getElem?
        intro k
        by_cases hk : k < 40
        · rw [hnode k hk, groupNode_getElem? _ _ _ _ hk, zero_node_val]
          have e1 : min width.val (data.length - idx.val * width.val) = width.val := by
            simp only [Slice.length] at *; scalar_tac
          rw [e1, hstart]
          split <;> split <;> first | rfl | (exfalso; omega) | rw [List.getElem?_replicate, ite_eq_left hk]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none]
          rw [groupNode_length _ _ _ hw]; omega
  · simp only [WP.spec_ok]
    have : idx.val = count.val := by scalar_tac
    rw [hchunks, this]
termination_by count.val - idx.val
decreasing_by all_goals scalar_decr_tac

theorem merkle8526.pack_groups.spec (data : Slice Std.U8) (width : Std.Usize) (hw0 : 0 < width.val)
    (hw : width.val ≤ 40) :
    merkle8526.pack_groups data width ⦃ r => ∃ v, r = .Ok v ∧
      v.val.map (·.val) =
        (List.range ((data.length + width.val - 1) / width.val)).map
          (groupNode data.val width.val) ⦄ := by
  unfold merkle8526.pack_groups
  step with ceil_div.spec' as ⟨ count, hcount ⟩
  step with try_vec_with_capacity.spec' as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with pack_groups_outer.spec data width count (alloc.vec.Vec.new Node) 0#usize hw0 hw
    (by simpa using hcount) (by scalar_tac) (by simp) as ⟨ chunks, hc ⟩
  exact ⟨ chunks, rfl, by rw [hc, hcount]; rfl ⟩


theorem bytes_replicate_zero (m : Nat) :
    bytes (List.replicate m 0#u8) = ⟨Array.replicate m 0⟩ := by
  apply ByteArray.ext
  simp [bytes, List.map_replicate]
  exact Or.inr rfl

theorem bytes_drop_take (l : List Std.U8) (a w : Nat) :
    bytes ((l.drop a).take w) = (bytes l).extract a (a + w) := by
  apply ByteArray.ext
  simp [bytes, List.map_take, List.map_drop]

theorem chunksOf_eq (l : List Node) :
    chunksOf l = ((l.map (·.val)).map bytes).toArray := by
  simp [chunksOf, List.map_map, Function.comp_def]

/-- **The groups of 40 bytes are EthLib's `packBytes40`.** -/
theorem groups40_eq_packBytes40 (data : List Std.U8) :
    (((List.range ((data.length + 40 - 1) / 40)).map (groupNode data 40)).map bytes).toArray =
      Eip8526.packBytes40 (bytes data) := by
  apply Array.ext
  · simp [Eip8526.packBytes40, Eip8526.chunksForBytes40]
  · intro i h1 h2
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Eip8526.packBytes40,
      Array.getElem_ofFn]
    simp only [groupNode, Libssz.Proofs.bytes_append, bytes_drop_take, bytes_replicate_zero]
    congr 2
    rw [← bytes_drop_take]
    simp


/-- **`pack_bytes_40` is EthLib's `packBytes40`**: 40-byte chunks, the last one padded with
zeros. It never fails (allocation is assumed to succeed). -/
@[step]
theorem merkle8526.pack_bytes_40.spec (data : Slice Std.U8) :
    merkle8526.pack_bytes_40 data ⦃ r =>
      ∃ v, r = .Ok v ∧ chunksOf v.val = Eip8526.packBytes40 (bytes data.val) ⦄ := by
  unfold merkle8526.pack_bytes_40
  apply WP.spec_mono (merkle8526.pack_groups.spec data 40#usize (by decide) (by decide))
  rintro r ⟨ v, rfl, hv ⟩
  refine ⟨ v, rfl, ?_ ⟩
  rw [chunksOf_eq, hv]
  exact groups40_eq_packBytes40 data.val

private theorem masked_bits_loop.spec (bits : Slice Std.U8) (num_bytes : Std.Usize)
    (masked : alloc.vec.Vec Std.U8) (i : Std.Usize) (hn : num_bytes.val ≤ bits.length)
    (hi : i.val ≤ num_bytes.val) (hm : masked.val = bits.val.take i.val) :
    merkle8526.masked_bits_loop bits num_bytes masked i ⦃ r =>
      r.val = bits.val.take num_bytes.val ⦄ := by
  unfold merkle8526.masked_bits_loop
  spec_split
  · step as ⟨ x, hx ⟩
    step as ⟨ m1, hm1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply masked_bits_loop.spec bits num_bytes m1 i1 hn (by scalar_tac)
    rw [hm1, hm, hi1, hx, List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]
    rfl
  · simp only [WP.spec_ok]
    rw [hm, show i.val = num_bytes.val by scalar_tac]
termination_by num_bytes.val - i.val
decreasing_by scalar_decr_tac

theorem merkle8526.masked_bits.err_spec (bits : Slice Std.U8) (num_bits : Std.Usize)
    (hlt : bits.length < (num_bits.val + 7) / 8) :
    merkle8526.masked_bits bits num_bits ⦃ r => r = .Err .InvalidEncoding ⦄ := by
  unfold merkle8526.masked_bits
  step with ceil_div.spec' num_bits 8#usize (by decide) as ⟨ nb, hnb ⟩
  have hnb' : nb.val = (num_bits.val + 7) / 8 := by simpa using hnb
  split
  · simp only [WP.spec_ok]
  · rename_i hge
    exfalso; simp only [Slice.length] at *; scalar_tac

theorem merkle8526.masked_bits.ok_spec (bits : Slice Std.U8) (num_bits : Std.Usize)
    (hge : (num_bits.val + 7) / 8 ≤ bits.length) :
    merkle8526.masked_bits bits num_bits ⦃ r =>
      ∃ v, r = .Ok v ∧ v.val.length = (num_bits.val + 7) / 8 ∧
        ∀ k < (num_bits.val + 7) / 8, (v.val[k]!).val =
          if num_bits.val % 8 ≠ 0 ∧ k = (num_bits.val + 7) / 8 - 1 then
            (bits.val[k]!).val % 2 ^ (num_bits.val % 8)
          else (bits.val[k]!).val ⦄ := by
  unfold merkle8526.masked_bits
  step with ceil_div.spec' num_bits 8#usize (by decide) as ⟨ nb, hnb ⟩
  have hnb' : nb.val = (num_bits.val + 7) / 8 := by simpa using hnb
  split
  · rename_i hlt
    exfalso; simp only [Slice.length] at *; scalar_tac
  · rename_i hge'
    step with try_vec_with_capacity.spec' as ⟨ r, hr ⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with masked_bits_loop.spec bits nb (alloc.vec.Vec.new Std.U8) 0#usize
      (by scalar_tac) (by scalar_tac) (by simp) as ⟨ masked, hmasked ⟩
    step as ⟨ rem, hrem ⟩
    have hml : masked.val.length = (num_bits.val + 7) / 8 := by
      rw [hmasked, List.length_take]; simp only [Slice.length] at *; scalar_tac
    split
    · rename_i hrem0
      have hr8 : rem.val < 8 := by rw [hrem]; exact Nat.mod_lt _ (by decide)
      have hr0 : rem.val ≠ 0 := by
        intro h
        have e : rem = 0#usize := UScalar.eq_of_val_eq (by simp [h])
        rw [e] at hrem0; simp at hrem0
      step with U8.ShiftLeft_spec 1#u8 rem hr8 as ⟨ i1, hi1, _ ⟩
      have hi1v : i1.val = 2 ^ rem.val := by
        rw [hi1, Nat.one_shiftLeft, U8.size_def]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by rw [U8.numBits_def]; exact hr8))
      step with U8.sub_spec (x := i1) (y := 1#u8) (by rw [hi1v]; simp)
        as ⟨ i2, hi2 ⟩
      have hnb1 : 1 ≤ nb.val := by
        rw [hnb']; have := Nat.mod_lt num_bits.val (show 0 < 8 by decide); omega
      step as ⟨ i3, hi3 ⟩
      step with alloc.vec.Vec.index_mut_usize_spec masked i3 (by scalar_tac) as ⟨ x, back, hx, hback ⟩
      step as ⟨ i5, hi5, _ ⟩
      subst hback
      refine ⟨ _, rfl, by simp [hml], ?_ ⟩
      intro k hk
      have hkl : k < masked.val.length := by omega
      rw [getElem!_pos _ _ (by simpa using hkl)]
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
      by_cases hk3 : k = i3.val
      · rw [ite_eq_left hk3.symm, ite_eq_left ⟨ by omega, by rw [hk3, hi3, hnb'] ⟩]
        rw [hi5, UScalar.val_and, hi2, hi1v, Nat.and_two_pow_sub_one_eq_mod, hx]
        simp only [hrem]
        congr 2
        rw [getElem!_pos _ _ (by simp only [Slice.length] at *; scalar_tac)]
        simp only [hmasked, List.getElem_take, hk3]
      · rw [ite_eq_right (fun h => hk3 h.symm),
          ite_eq_right (by intro h; exact hk3 (by rw [h.2, hi3, hnb']))]
        rw [getElem!_pos _ _ (by simp only [Slice.length] at *; scalar_tac)]
        simp only [hmasked, List.getElem_take]
    · rename_i hrem0
      have hr0 : rem.val = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hrem0
        rw [hrem0]; rfl
      simp only [WP.spec_ok]
      refine ⟨ _, rfl, hml, ?_ ⟩
      intro k hk
      rw [ite_eq_right (by rw [← hrem]; omega)]
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp only [Slice.length] at *; omega)]
      simp only [hmasked, List.getElem_take]


/-! ### Bits -/

/-- Bit `o` of a byte, as EthLib reads it, is the `testBit` of its number. Checked over all
256 bytes and 8 bits. -/
theorem bit_testBit40 (b : UInt8) (o : Nat) (h : o < 8) :
    ((b >>> UInt8.ofNat o) &&& 1 == 1) = b.toNat.testBit o := by
  have key : ∀ f : Fin 256, ∀ o, o < 8 →
      ((UInt8.ofBitVec (BitVec.ofFin f) >>> UInt8.ofNat o) &&& 1 == 1) =
        (UInt8.ofBitVec (BitVec.ofFin f)).toNat.testBit o := by decide +kernel
  cases b with
  | ofBitVec bv => cases bv with
    | ofFin f => exact key f o h

theorem testBit_byte_high40 (b : UInt8) (o : Nat) (h : 8 ≤ o) :
    b.toNat.testBit o = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by norm_num) h))

theorem byte_eq_of_testBit40 {a b : UInt8}
    (h : ∀ o, o < 8 → a.toNat.testBit o = b.toNat.testBit o) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro o
  by_cases ho : o < 8
  · exact h o ho
  · rw [testBit_byte_high40 a o (by omega), testBit_byte_high40 b o (by omega)]

theorem unpackBits_size40 (B : Bytes) (n : Nat) : (unpackBits B n).size = n := by
  simp [unpackBits]

theorem unpackBits_get40 (B : Bytes) (n p : Nat) (hp : p < n) :
    (unpackBits B n)[p]'(by rw [unpackBits_size40]; exact hp) = (B[p / 8]?.getD 0).toNat.testBit (p % 8) := by
  simp only [unpackBits, Array.getElem_map, Array.getElem_range]
  exact bit_testBit40 _ _ (Nat.mod_lt _ (by norm_num))

theorem packBits_testBit40 (bits : Array Bool) (k i o : Nat) (hi : i < k) (ho : o < 8) :
    ((packBits bits k)[i]'(by simpa [packBits] using hi)).toNat.testBit o =
      bits[i * 8 + o]?.getD false := by
  rw [← bit_testBit40 _ _ ho]
  simp only [packBits, EthLib.Base.byteArray_getElem_mk, Array.getElem_ofFn]
  exact packByte_bit bits i o ho

/-- The bits of a bitfield of `n` bits stored in `l`, bit `i` in bit `i % 8` of byte `i / 8`:
what EthLib's `Value.bits` holds. -/
def bitsOf (l : List Std.U8) (n : Nat) : Array Bool := unpackBits (bytes l) n

@[simp] theorem bitsOf_size (l : List Std.U8) (n : Nat) : (bitsOf l n).size = n := by
  simp [bitsOf, unpackBits_size40]

/-- The bytes that `masked_bits` keeps are EthLib's packing of the `n` bits. -/
theorem masked_eq_packBits (bits : List Std.U8) (n : Nat) (v : List Std.U8)
    (hlen : v.length = (n + 7) / 8) (hb : (n + 7) / 8 ≤ bits.length)
    (hv : ∀ k < (n + 7) / 8, (v[k]!).val =
      if n % 8 ≠ 0 ∧ k = (n + 7) / 8 - 1 then (bits[k]!).val % 2 ^ (n % 8)
      else (bits[k]!).val) :
    bytes v = packBits (bitsOf bits n) ((n + 7) / 8) := by
  apply ByteArray.ext_getElem
  · simp [packBits, hlen]
  · intro i h1 h2
    have hi : i < (n + 7) / 8 := by simpa [hlen] using h1
    apply byte_eq_of_testBit40
    intro o ho
    rw [packBits_testBit40 _ _ _ _ hi ho]
    have hl : ((bytes v)[i]'h1).toNat = (v[i]!).val := by
      rw [getElem!_pos _ _ (by omega)]
      simp [bytes]
    rw [hl, hv i hi]
    have hbi : ((bytes bits)[i]?.getD 0).toNat = (bits[i]!).val := by
      rw [getElem!_pos _ _ (by omega)]
      simp [bytes, List.getElem?_eq_getElem (show i < bits.length by omega)]
    by_cases hlt : i * 8 + o < n
    · rw [Array.getElem?_eq_getElem (by rw [bitsOf_size]; omega), Option.getD_some]
      have hu := unpackBits_get40 (bytes bits) n (i * 8 + o) hlt
      simp only [bitsOf]
      rw [hu]
      have e1 : (i * 8 + o) / 8 = i := by omega
      have e2 : (i * 8 + o) % 8 = o := by omega
      rw [e1, e2, hbi]
      split
      · rename_i hc
        rw [Nat.testBit_mod_two_pow]
        have : o < n % 8 := by omega
        simp [this]
      · rfl
    · rw [Array.getElem?_eq_none (by rw [bitsOf_size]; omega), Option.getD_none]
      split
      · rename_i hc
        rw [Nat.testBit_mod_two_pow]
        have : ¬ o < n % 8 := by omega
        simp [this]
      · rename_i hc
        exfalso
        apply hlt
        rcases Nat.eq_zero_or_pos (n % 8) with h0 | h0
        · omega
        · have : i < (n + 7) / 8 - 1 := by
            rcases Nat.lt_or_ge i ((n + 7) / 8 - 1) with h | h
            · exact h
            · exact absurd ⟨ by omega, by omega ⟩ hc
          omega

/-- **`pack_bits_40` is EthLib's `packBits40`** of the first `num_bits` bits: 320 bits per
chunk; the bits from `num_bits` on are ignored. A buffer shorter than `⌈num_bits / 8⌉` bytes is
`InvalidEncoding`. -/
@[step]
theorem merkle8526.pack_bits_40.spec (bits : Slice Std.U8) (num_bits : Std.Usize) :
    merkle8526.pack_bits_40 bits num_bits ⦃ r =>
      if bits.length < (num_bits.val + 7) / 8 then r = .Err .InvalidEncoding
      else ∃ v, r = .Ok v ∧
        chunksOf v.val = Eip8526.packBits40 (bitsOf bits.val num_bits.val) ⦄ := by
  unfold merkle8526.pack_bits_40
  by_cases hlt : bits.length < (num_bits.val + 7) / 8
  · step with merkle8526.masked_bits.err_spec bits num_bits hlt as ⟨ r, hr ⟩
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, hlt]
  · step with merkle8526.masked_bits.ok_spec bits num_bits (by omega) as ⟨ r, v, hr, hvl, hv ⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (merkle8526.pack_groups.spec _ 40#usize (by decide) (by decide))
    rintro r ⟨ w, rfl, hw ⟩
    rw [ite_eq_right hlt]
    refine ⟨ w, rfl, ?_ ⟩
    rw [chunksOf_eq, hw]
    have hvd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    have hlen' : (alloc.vec.Vec.deref v).length = v.val.length := by
      simp [Slice.length, hvd]
    simp only [hlen', hvd, show (40#usize).val = 40 from rfl]
    rw [groups40_eq_packBytes40, masked_eq_packBits bits.val num_bits.val v.val hvl
      (by simp only [Slice.length] at hlt; omega) hv]
    unfold Eip8526.packBits40
    split
    · rename_i he
      have h0 : num_bits.val = 0 := by
        have := Array.isEmpty_iff_size_eq_zero.mp he; simpa using this
      simp [h0, packBits, Eip8526.packBytes40, Eip8526.chunksForBytes40]
    · simp


/-! ### Whole-element packing -/

/-- Chunk `c` of whole-element packing: the encodings of the values `c * pc` to `c * pc + pc`
(those that exist), one after the other, then zeros up to 40 bytes. -/
def basicNode {T : Type} (enc : T → List Std.U8) (values : List T) (pc c : Nat) :
    List Std.U8 :=
  let joined := ((values.drop (c * pc)).take pc).flatMap enc
  joined ++ List.replicate (40 - joined.length) 0#u8

private theorem flatMap_uniform_length {T : Type} (enc : T → List Std.U8) (w : Nat)
    (henc : ∀ t, (enc t).length = w) (l : List T) : (l.flatMap enc).length = w * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, henc, ih, Nat.mul_succ]; omega

private theorem flatMap_uniform_getElem? {T : Type} [Inhabited T] (enc : T → List Std.U8)
    (w : Nat) (hw : 0 < w) (henc : ∀ t, (enc t).length = w) (l : List T) (k : Nat) :
    (l.flatMap enc)[k]? = if k < w * l.length then (enc l[k / w]!)[k % w]? else none := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons]
    by_cases hk : k < w
    · rw [List.getElem?_append_left (by rw [henc]; exact hk)]
      rw [ite_eq_left (by simp; nlinarith)]
      rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      simp
    · obtain ⟨ m, rfl ⟩ : ∃ m, k = m + w := ⟨ k - w, by omega ⟩
      rw [List.getElem?_append_right (by rw [henc]; omega), henc, Nat.add_sub_cancel, ih m,
        Nat.add_div_right m hw, Nat.add_mod_right]
      simp only [List.length_cons, Nat.mul_succ]
      by_cases hm : m < w * t.length
      · rw [ite_eq_left hm, ite_eq_left (by omega)]
        simp
      · rw [ite_eq_right hm, ite_eq_right (by omega)]


theorem basicNode_getElem? {T : Type} [Inhabited T] (enc : T → List Std.U8) (w : Nat)
    (hw : 0 < w) (henc : ∀ t, (enc t).length = w) (values : List T) (pc c k : Nat)
    (hpc : pc * w ≤ 40) (hk : k < 40) :
    (basicNode enc values pc c)[k]? =
      if k / w < pc ∧ c * pc + k / w < values.length then
        (enc values[c * pc + k / w]!)[k % w]?
      else some 0#u8 := by
  simp only [basicNode]
  generalize hqd : k / w = q
  have hm : ((values.drop (c * pc)).take pc).length = min pc (values.length - c * pc) := by
    simp [List.length_take, List.length_drop]
  have hjl := flatMap_uniform_length enc w henc ((values.drop (c * pc)).take pc)
  rw [hm] at hjl
  have hwm : w * min pc (values.length - c * pc) ≤ 40 := by
    have := Nat.mul_le_mul_left w (Nat.min_le_left pc (values.length - c * pc)); nlinarith
  by_cases hkm : k < w * min pc (values.length - c * pc)
  · rw [List.getElem?_append_left (by omega),
      flatMap_uniform_getElem? enc w hw henc _ k, hm, ite_eq_left hkm]
    have hq : q < min pc (values.length - c * pc) := by
      rw [← hqd, Nat.div_lt_iff_lt_mul hw]; rw [Nat.mul_comm] at hkm; exact hkm
    rw [hqd, ite_eq_left ⟨ by omega, by omega ⟩]
    congr 2
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]
    simp [List.getElem_take, List.getElem_drop]
  · rw [List.getElem?_append_right (by omega), hjl, List.getElem?_replicate,
      ite_eq_left (by omega)]
    rw [ite_eq_right]
    intro ⟨ h1, h2 ⟩
    apply hkm
    have : q < min pc (values.length - c * pc) := by omega
    rw [← hqd, Nat.div_lt_iff_lt_mul hw] at this; rw [Nat.mul_comm]; exact this

theorem basicNode_length {T : Type} (enc : T → List Std.U8) (w : Nat)
    (henc : ∀ t, (enc t).length = w) (values : List T) (pc c : Nat) (hpc : pc * w ≤ 40) :
    (basicNode enc values pc c).length = 40 := by
  simp only [basicNode, List.length_append, List.length_replicate]
  have hjl := flatMap_uniform_length enc w henc ((values.drop (c * pc)).take pc)
  have : ((values.drop (c * pc)).take pc).length ≤ pc := by simp
  have : w * ((values.drop (c * pc)).take pc).length ≤ 40 := by nlinarith
  omega

private theorem pack_basic_inner.spec {T : Type} [Inhabited T] (inst : merkle8526.types.Basic40 T)
    (enc : T → List Std.U8) (w : Std.Usize)
    (hwrite : ∀ t (s : Slice Std.U8), s.length = w.val →
      inst.write_le t s ⦃ s' => s'.val = enc t ⦄)
    (henc : ∀ t, (enc t).length = w.val)
    (values : Slice T) (pc c : Std.Usize) (node : Node) (j : Std.Usize)
    (hw0 : 0 < w.val) (hpc : pc.val * w.val ≤ 40) (hj : j.val ≤ pc.val)
    (hbound : c.val * pc.val + pc.val ≤ Usize.max) :
    merkle8526.pack_basic_40_loop0_loop0 inst w values pc c node j ⦃ r =>
      ∀ k < 40, r.val[k]? =
        if j.val ≤ k / w.val ∧ k / w.val < pc.val ∧ c.val * pc.val + k / w.val < values.length
        then (enc (values.val[c.val * pc.val + k / w.val]!))[k % w.val]?
        else node.val[k]? ⦄ := by
  unfold merkle8526.pack_basic_40_loop0_loop0
  spec_split
  · rename_i hjlt
    have hjpc : j.val < pc.val := by scalar_tac
    have hmul : c.val * pc.val ≤ Usize.max := by omega
    step as ⟨ i1, hi1 ⟩
    step as ⟨ idx, hidx ⟩
    have hjw : j.val * w.val ≤ 40 := le_trans (Nat.mul_le_mul_right _ (le_of_lt hjpc)) hpc
    have hj1w : (j.val + 1) * w.val ≤ 40 := le_trans (Nat.mul_le_mul_right _ hjpc) hpc
    -- How `k / w` compares with `j`.
    have hcmp : ∀ k, (k / w.val < j.val ↔ k < j.val * w.val) ∧
        (j.val + 1 ≤ k / w.val ↔ (j.val + 1) * w.val ≤ k) := fun k =>
      ⟨ Nat.div_lt_iff_lt_mul hw0, Nat.le_div_iff_mul_le hw0 ⟩
    split
    · rename_i hidxlt
      step as ⟨ t, ht ⟩
      step as ⟨ i3, hi3 ⟩
      step as ⟨ i4, hi4 ⟩
      step as ⟨ i5, hi5 ⟩
      have h35 : i3.val ≤ i5.val := by
        rw [hi3, hi5, hi4]; exact Nat.mul_le_mul_right _ (by omega)
      have h540 : i5.val ≤ 40 := by rw [hi5, hi4]; exact hj1w
      step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step node { start := i3, «end» := i5 }
        (by scalar_tac) (by scalar_tac) as ⟨ sb, hs0, hs0len, hback ⟩
      obtain ⟨ s0, back ⟩ := sb
      dsimp only at hs0 hs0len hback ⊢
      step with hwrite t s0 (by rw [hs0len, hi5, hi3, hi4, Nat.add_mul, Nat.one_mul]; omega)
        as ⟨ s1, hs1 ⟩
      step as ⟨ j1, hj1 ⟩
      apply WP.spec_mono (pack_basic_inner.spec inst enc w hwrite henc values pc c (back s1) j1
        hw0 hpc (by scalar_tac) hbound)
      intro r hr k hk
      rw [hr k hk, hback s1, hs1]
      generalize hqd : k / w.val = q at *
      have hc1 := (hcmp k).1
      have hc2 := (hcmp k).2
      rw [hqd] at hc1 hc2
      rcases Nat.lt_trichotomy q j.val with hlt | heq | hgt
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          List.setSlice!_getElem?_prefix _ _ _ _ (by rw [hi3]; exact hc1.mp hlt)]
      · subst heq
        have hdm := Nat.div_add_mod k w.val
        rw [hqd, Nat.mul_comm] at hdm
        have hmod := Nat.mod_lt k hw0
        rw [ite_eq_right (by omega), ite_eq_left ⟨ le_refl _, hjpc, by scalar_tac ⟩,
          List.setSlice!_getElem?_middle _ _ _ _ ⟨ by rw [hi3]; omega,
            by rw [henc, hi3]; omega, by simp; omega ⟩]
        rw [hi3, show k - j.val * w.val = k % w.val by omega, ht]
        congr 2
        rw [getElem!_pos _ _ (by scalar_tac)]
        simp only [hidx, hi1]
      · have hge := hc2.mp (by omega)
        by_cases hcond : q < pc.val ∧ c.val * pc.val + q < values.length
        · rw [ite_eq_left ⟨ by omega, hcond ⟩, ite_eq_left ⟨ by omega, hcond ⟩]
        · rw [ite_eq_right (fun h => hcond ⟨ h.2.1, h.2.2 ⟩), ite_eq_right (fun h => hcond ⟨ h.2.1, h.2.2 ⟩),
            List.setSlice!_getElem?_suffix _ _ _ _ (by
              rw [henc, hi3, ← Nat.succ_mul]; exact hge)]
    · rename_i hidxge
      step as ⟨ j1, hj1 ⟩
      apply WP.spec_mono (pack_basic_inner.spec inst enc w hwrite henc values pc c node j1
        hw0 hpc (by scalar_tac) hbound)
      intro r hr k hk
      rw [hr k hk]
      generalize hqd : k / w.val = q at *
      rcases Nat.lt_trichotomy q j.val with hlt | heq | hgt
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · subst heq
        rw [ite_eq_right (by omega), ite_eq_right (by intro h; scalar_tac)]
      · by_cases hcond : q < pc.val ∧ c.val * pc.val + q < values.length
        · rw [ite_eq_left ⟨ by omega, hcond ⟩, ite_eq_left ⟨ by omega, hcond ⟩]
        · rw [ite_eq_right (fun h => hcond ⟨ h.2.1, h.2.2 ⟩), ite_eq_right (fun h => hcond ⟨ h.2.1, h.2.2 ⟩)]
  · simp only [WP.spec_ok]
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by pc.val - j.val
decreasing_by all_goals scalar_decr_tac


private theorem pack_basic_outer.spec {T : Type} [Inhabited T] (inst : merkle8526.types.Basic40 T)
    (enc : T → List Std.U8) (w : Std.Usize)
    (hwrite : ∀ t (s : Slice Std.U8), s.length = w.val →
      inst.write_le t s ⦃ s' => s'.val = enc t ⦄)
    (henc : ∀ t, (enc t).length = w.val)
    (values : Slice T) (pc count : Std.Usize) (chunks : alloc.vec.Vec Node) (c : Std.Usize)
    (hw0 : 0 < w.val) (hpc0 : 0 < pc.val) (hpc : pc.val * w.val ≤ 40)
    (hcount : count.val = (values.length + pc.val - 1) / pc.val) (hc : c.val ≤ count.val)
    (hlen : values.length + 40 ≤ Usize.max)
    (hchunks : chunks.val.map (·.val) =
      (List.range c.val).map (basicNode enc values.val pc.val)) :
    merkle8526.pack_basic_40_loop0 inst w values pc count chunks c ⦃ r =>
      r.val.map (·.val) = (List.range count.val).map (basicNode enc values.val pc.val) ⦄ := by
  unfold merkle8526.pack_basic_40_loop0
  spec_split
  · rename_i hlt
    have hlt' : c.val + 1 ≤ count.val := by scalar_tac
    have hmul : (c.val + 1) * pc.val ≤ values.length + pc.val - 1 := by
      rw [hcount] at hlt'
      exact (Nat.le_div_iff_mul_le hpc0).mp hlt'
    have hpc40 : pc.val ≤ 40 := le_trans (Nat.le_mul_of_pos_right _ hw0) hpc
    have hbound : c.val * pc.val + pc.val ≤ Usize.max := by
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    step with pack_basic_inner.spec inst enc w hwrite henc values pc c merkle8526.ZERO_NODE_40
      0#usize hw0 hpc (by scalar_tac) hbound as ⟨ node, hnode ⟩
    have hcl : chunks.length = c.val := by
      have := congrArg List.length hchunks; simpa using this
    step as ⟨ chunks1, hchunks1 ⟩
    step as ⟨ c1, hc1 ⟩
    apply WP.spec_mono (pack_basic_outer.spec inst enc w hwrite henc values pc count chunks1 c1
      hw0 hpc0 hpc hcount (by scalar_tac) hlen ?_)
    · intro r hr; exact hr
    · rw [hchunks1, List.map_append, hchunks, hc1, List.range_succ, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 40
      · rw [hnode k hk, basicNode_getElem? enc w.val hw0 henc _ _ _ _ hpc hk, zero_node_val]
        by_cases hcond : k / w.val < pc.val ∧ c.val * pc.val + k / w.val < values.length
        · rw [ite_eq_left ⟨ Nat.zero_le _, hcond ⟩, ite_eq_left hcond]
        · rw [ite_eq_right (fun h => hcond ⟨ h.2.1, h.2.2 ⟩), ite_eq_right hcond, List.getElem?_replicate,
            ite_eq_left hk]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none]
        rw [basicNode_length enc w.val henc _ _ _ hpc]; omega
  · simp only [WP.spec_ok]
    rw [hchunks, show c.val = count.val by scalar_tac]
termination_by count.val - c.val
decreasing_by scalar_decr_tac

/-- **`pack_basic_40` for a basic type of `w` bytes**: chunk `c` holds the encodings of the
values `c * (40 / w)` to `c * (40 / w) + 40 / w - 1`, then zeros (`basicNode`). -/
theorem pack_basic_40.spec_generic {T : Type} [Inhabited T] (inst : merkle8526.types.Basic40 T)
    (enc : T → List Std.U8) (w : Std.Usize) (hsize : inst.SIZE = ok w)
    (hw0 : 0 < w.val) (hw40 : w.val ≤ 40)
    (hwrite : ∀ t (s : Slice Std.U8), s.length = w.val →
      inst.write_le t s ⦃ s' => s'.val = enc t ⦄)
    (henc : ∀ t, (enc t).length = w.val)
    (values : Slice T) (hlen : values.length + 40 ≤ Usize.max) :
    merkle8526.pack_basic_40 inst values ⦃ r => ∃ v, r = .Ok v ∧
      v.val.map (·.val) = (List.range ((values.length + 40 / w.val - 1) / (40 / w.val))).map
        (basicNode enc values.val (40 / w.val)) ⦄ := by
  unfold merkle8526.pack_basic_40
  rw [hsize]
  simp only [bind_ok]
  step as ⟨ pc, hpc ⟩
  have hpc0 : 0 < pc.val := by rw [hpc]; exact Nat.div_pos hw40 hw0
  step with ceil_div.spec' values.len pc hpc0 as ⟨ count, hcount ⟩
  step with try_vec_with_capacity.spec' as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with pack_basic_outer.spec inst enc w hwrite henc values pc count
    (alloc.vec.Vec.new Node) 0#usize hw0 hpc0
    (by rw [hpc]; exact Nat.div_mul_le_self 40 w.val) (by simpa using hcount)
    (by scalar_tac) hlen (by simp) as ⟨ chunks, hc ⟩
  refine ⟨ chunks, rfl, ?_ ⟩
  rw [hc, hcount, hpc]
  rfl


private theorem concatParts_foldl (l : List Bytes) (acc : Bytes) :
    l.foldl (fun a p => a ++ p) acc = acc ++ l.foldl (fun a p => a ++ p) .empty := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ x), ih (ByteArray.empty ++ x)]
    simp [ByteArray.append_assoc]

private theorem concatParts_cons (x : Bytes) (l : List Bytes) :
    Eip8526.concatParts (x :: l) = x ++ Eip8526.concatParts l := by
  unfold Eip8526.concatParts
  rw [List.foldl_cons, concatParts_foldl]
  simp

/-- Concatenating the encodings as EthLib parts is the bytes of their concatenation. -/
theorem concatParts_map_bytes {T : Type} (enc : T → List Std.U8) (l : List T) :
    Eip8526.concatParts (l.map fun t => bytes (enc t)) = bytes (l.flatMap enc) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, concatParts_cons, ih, List.flatMap_cons, Libssz.Proofs.bytes_append]

/-- **The chunks of whole-element packing are EthLib's `packGroups40`** of the encodings. -/
theorem basicNodes_eq_packGroups40 {T : Type} [Inhabited T] (enc : T → List Std.U8)
    (values : List T) (pc : Nat) (hpc0 : 0 < pc) :
    (((List.range ((values.length + pc - 1) / pc)).map (basicNode enc values pc)).map
        bytes).toArray =
      Eip8526.packGroups40 pc (values.map fun t => bytes (enc t)) := by
  unfold Eip8526.packGroups40
  rw [ite_eq_right (by simp; omega)]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_ofFn]
    simp only [basicNode, Libssz.Proofs.bytes_append, bytes_replicate_zero]
    have hsl : ((values.map fun t => bytes (enc t)).toArray.extract (i * pc)
        (i * pc + pc)).toList = ((values.drop (i * pc)).take pc).map fun t => bytes (enc t) := by
      simp [List.extract_eq_take_drop, List.map_take, List.map_drop]
    rw [hsl, concatParts_map_bytes]
    simp

private theorem serializeEach_uint' (w : Nat) :
    ∀ ns : List Nat, (∀ n ∈ ns, n < 2 ^ (8 * w)) →
      serializeEach (.uint w) (ns.map .uint) = .ok (ns.map (uintBytes w)) := by
  intro ns h
  induction ns with
  | nil => exact serializeEach_nil _
  | cons n rest ih =>
    rw [List.map_cons, serializeEach_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hn := h n List.mem_cons_self
    simp [serialize, hn]
    rfl

/-- EthLib's whole-element packing of `w`-byte integers: `packGroups40 (40 / w)` of their
little-endian encodings. -/
theorem packBasic40_uint (w : Nat) (hw : w ∈ [1, 2, 4, 8, 16, 32]) (ns : List Nat)
    (hfit : ∀ n ∈ ns, n < 2 ^ (8 * w)) :
    Eip8526.packBasic40 (.uint w) (ns.map .uint) =
      .ok (Eip8526.packGroups40 (40 / w) (ns.map (uintBytes w))) := by
  unfold Eip8526.packBasic40 Eip8526.itemsPerChunk40 Eip8526.basicByteWidth
  simp only [hw, ↓reduceIte]
  rw [serializeEach_uint' w ns hfit]
  rfl


/-! ### The basic types -/

private theorem uintBytes_leValue (l : List Std.U8) (hl : l.length = 32) :
    uintBytes 32 (Libssz.Proofs.leValue UScalar.val l) = bytes l := by
  let v : Vector UInt8 32 := ⟨(l.map byte).toArray, by simp [hl]⟩
  have hv : Libssz.Proofs.leValue UScalar.val l = EthLib.Base.ByteOrder.ofLE v := by
    rw [EthLib.Base.ByteOrder.ofLE_eq_foldr]
    have e : (UInt8.toNat ∘ byte) = UScalar.val (ty := UScalarTy.U8) := by
      funext b; simp
    rw [← e, ← Libssz.Proofs.leValue_map]
    rfl
  rw [hv, uintBytes, EthLib.Base.ByteOrder.toLE_ofLE]
  rfl

private theorem leValue_lt (l : List Std.U8) :
    Libssz.Proofs.leValue UScalar.val l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [Libssz.Proofs.leValue]
  | cons b t ih =>
    simp only [Libssz.Proofs.leValue, List.foldr_cons, List.length_cons] at *
    have hb : b.val < 256 := by scalar_tac
    rw [show 8 * (t.length + 1) = 8 * t.length + 8 by ring, Nat.pow_add]
    omega

theorem encU8_eq (x : Std.U8) : (core.num.U8.to_le_bytes x).val = [x] := by
  have h := core.num.U8.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h]
  simp [BitVec.toLEBytes]

private theorem bytes_u16 (x : Std.U16) :
    bytes (core.num.U16.to_le_bytes x).val = uintBytes 2 x.val := by
  have h := core.num.U16.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h, Libssz.Proofs.bytes_toLEBytes 2 x.bv (by rfl)]
  rfl

private theorem bytes_u64 (x : Std.U64) :
    bytes (core.num.U64.to_le_bytes x).val = uintBytes 8 x.val := by
  have h := core.num.U64.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h, Libssz.Proofs.bytes_toLEBytes 8 x.bv (by rfl)]
  rfl

private theorem bytes_u128 (x : Std.U128) :
    bytes (core.num.U128.to_le_bytes x).val = uintBytes 16 x.val := by
  have h := core.num.U128.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h, Libssz.Proofs.bytes_toLEBytes 16 x.bv (by rfl)]
  rfl

private theorem write_le_u8 (t : Std.U8) (s : Slice Std.U8) (h : s.length = 1) :
    U8.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le t s ⦃ s' =>
      s'.val = (core.num.U8.to_le_bytes t).val ⦄ := by
  unfold U8.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s
      (Std.Array.to_slice (core.num.U8.to_le_bytes t)) (by simp [h]) as ⟨ s', hs' ⟩
  rw [hs']; simp [Array.to_slice]

private theorem write_le_u16 (t : Std.U16) (s : Slice Std.U8) (h : s.length = 2) :
    U16.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le t s ⦃ s' =>
      s'.val = (core.num.U16.to_le_bytes t).val ⦄ := by
  unfold U16.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s
      (Std.Array.to_slice (core.num.U16.to_le_bytes t)) (by simp [h]) as ⟨ s', hs' ⟩
  rw [hs']; simp [Array.to_slice]

private theorem write_le_u64 (t : Std.U64) (s : Slice Std.U8) (h : s.length = 8) :
    U64.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le t s ⦃ s' =>
      s'.val = (core.num.U64.to_le_bytes t).val ⦄ := by
  unfold U64.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s
      (Std.Array.to_slice (core.num.U64.to_le_bytes t)) (by simp [h]) as ⟨ s', hs' ⟩
  rw [hs']; simp [Array.to_slice]

private theorem write_le_u128 (t : Std.U128) (s : Slice Std.U8) (h : s.length = 16) :
    U128.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le t s ⦃ s' =>
      s'.val = (core.num.U128.to_le_bytes t).val ⦄ := by
  unfold U128.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s
      (Std.Array.to_slice (core.num.U128.to_le_bytes t)) (by simp [h]) as ⟨ s', hs' ⟩
  rw [hs']; simp [Array.to_slice]

private theorem write_le_u256 (t : merkle8526.types.Uint256) (s : Slice Std.U8)
    (h : s.length = 32) :
    merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le t s ⦃ s' =>
      s'.val = (t : Std.Array Std.U8 32#usize).val ⦄ := by
  unfold merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s
      (Std.Array.to_slice (t : Std.Array Std.U8 32#usize)) (by simp [h]) as ⟨ s', hs' ⟩
  rw [hs']; simp [Array.to_slice]


private theorem size_u8 :
    merkle8526.types.Basic40.SIZE U8.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 1#usize := by
  dsimp only
  unfold U8.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

private theorem size_u64 :
    merkle8526.types.Basic40.SIZE U64.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 8#usize := by
  dsimp only
  unfold U64.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

private theorem size_u128 :
    merkle8526.types.Basic40.SIZE U128.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 16#usize := by
  dsimp only
  unfold U128.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

private theorem size_u256 :
    merkle8526.types.Basic40.SIZE
      merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 32#usize := by
  dsimp only
  unfold merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

/-- **Whole-element packing of `u64`** (`pack_basic_40::<u64>`): EthLib's `packBasic40` of the
`uint64` values, five to a chunk. -/
@[step]
theorem merkle8526.pack_basic_40.u64_spec (values : Slice Std.U64)
    (hlen : values.length + 40 ≤ Usize.max) :
    merkle8526.pack_basic_40 U64.Insts.Libssz_merkleMerkle8526TypesBasic40 values ⦃ r =>
      ∃ v, r = .Ok v ∧ Eip8526.packBasic40 (.uint 8) (values.val.map fun x => .uint x.val) =
        .ok (chunksOf v.val) ⦄ := by
  apply WP.spec_mono (pack_basic_40.spec_generic _ (fun x => (core.num.U64.to_le_bytes x).val)
    8#usize size_u64 (by decide) (by decide) (fun t s h => write_le_u64 t s (by simpa using h))
    (by simp) values hlen)
  rintro r ⟨ v, rfl, hv ⟩
  refine ⟨ v, rfl, ?_ ⟩
  have hmap : (values.val.map fun x => Value.uint x.val) = (values.val.map (·.val)).map .uint := by
    simp
  rw [hmap, packBasic40_uint 8 (by decide) _ (by
    intro n hn; simp only [List.mem_map] at hn; obtain ⟨ x, _, rfl ⟩ := hn; scalar_tac),
    chunksOf_eq, hv]
  simp only [show (8#usize).val = 8 from rfl]
  rw [basicNodes_eq_packGroups40 _ values.val (40 / 8) (by decide)]
  simp [List.map_map, Function.comp_def, bytes_u64]

/-- **Whole-element packing of `u128`** (`pack_basic_40::<u128>`): EthLib's `packBasic40` of
the `uint128` values, two to a chunk, then 8 zero bytes. -/
@[step]
theorem merkle8526.pack_basic_40.u128_spec (values : Slice Std.U128)
    (hlen : values.length + 40 ≤ Usize.max) :
    merkle8526.pack_basic_40 U128.Insts.Libssz_merkleMerkle8526TypesBasic40 values ⦃ r =>
      ∃ v, r = .Ok v ∧ Eip8526.packBasic40 (.uint 16) (values.val.map fun x => .uint x.val) =
        .ok (chunksOf v.val) ⦄ := by
  apply WP.spec_mono (pack_basic_40.spec_generic _ (fun x => (core.num.U128.to_le_bytes x).val)
    16#usize size_u128 (by decide) (by decide) (fun t s h => write_le_u128 t s (by simpa using h))
    (by simp) values hlen)
  rintro r ⟨ v, rfl, hv ⟩
  refine ⟨ v, rfl, ?_ ⟩
  have hmap : (values.val.map fun x => Value.uint x.val) = (values.val.map (·.val)).map .uint := by
    simp
  rw [hmap, packBasic40_uint 16 (by decide) _ (by
    intro n hn; simp only [List.mem_map] at hn; obtain ⟨ x, _, rfl ⟩ := hn; scalar_tac),
    chunksOf_eq, hv]
  simp only [show (16#usize).val = 16 from rfl]
  rw [basicNodes_eq_packGroups40 _ values.val (40 / 16) (by decide)]
  simp [List.map_map, Function.comp_def, bytes_u128]

/-- The number a `uint256` holds: its 32 bytes, little-endian. -/
def uint256Val (x : merkle8526.types.Uint256) : Nat :=
  Libssz.Proofs.leValue UScalar.val (x : Std.Array Std.U8 32#usize).val

private instance instInhabitedUint256 : Inhabited merkle8526.types.Uint256 :=
  ⟨Std.Array.repeat 32#usize 0#u8⟩

/-- The bytes of a `uint256`. -/
private def encU256 (x : merkle8526.types.Uint256) : List Std.U8 :=
  (x : Std.Array Std.U8 32#usize).val

private theorem encU256_length (x : merkle8526.types.Uint256) :
    (encU256 x).length = (32#usize).val := by
  simp [encU256]

private theorem write_le_u256' (t : merkle8526.types.Uint256) (s : Slice Std.U8)
    (h : s.length = (32#usize).val) :
    merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40.write_le t s ⦃ s' =>
      s'.val = encU256 t ⦄ :=
  write_le_u256 t s (by simpa using h)

private theorem bytes_encU256 (x : merkle8526.types.Uint256) :
    bytes (encU256 x) = uintBytes 32 (uint256Val x) := by
  rw [encU256, uint256Val, uintBytes_leValue _ (by simp)]

/-- **Whole-element packing of `uint256`** (`pack_basic_40::<Uint256>`): EthLib's `packBasic40`
of the `uint256` values, one to a chunk, then 8 zero bytes. -/
@[step]
theorem merkle8526.pack_basic_40.u256_spec (values : Slice merkle8526.types.Uint256)
    (hlen : values.length + 40 ≤ Usize.max) :
    merkle8526.pack_basic_40 merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40
      values ⦃ r =>
      ∃ v, r = .Ok v ∧
        Eip8526.packBasic40 (.uint 32) (values.val.map fun x => .uint (uint256Val x)) =
          .ok (chunksOf v.val) ⦄ := by
  apply WP.spec_mono (pack_basic_40.spec_generic _ encU256 32#usize size_u256 (by decide)
    (by decide) write_le_u256' encU256_length values hlen)
  rintro r ⟨ v, rfl, hv ⟩
  refine ⟨ v, rfl, ?_ ⟩
  have hmap : (values.val.map fun x => Value.uint (uint256Val x)) =
      (values.val.map uint256Val).map .uint := by simp
  rw [hmap, packBasic40_uint 32 (by decide) _ (by
    intro n hn; simp only [List.mem_map] at hn; obtain ⟨ x, _, rfl ⟩ := hn
    have := leValue_lt (x : Std.Array Std.U8 32#usize).val
    simpa [uint256Val] using this),
    chunksOf_eq, hv]
  simp only [show (32#usize).val = 32 from rfl]
  rw [basicNodes_eq_packGroups40 _ values.val (40 / 32) (by decide)]
  simp [List.map_map, Function.comp_def, bytes_encU256]

/-- **Whole-element packing of `u8`** (`pack_basic_40::<u8>`, the chunks of a `ByteList`):
EthLib's `packBytes40` of the bytes. -/
@[step]
theorem merkle8526.pack_basic_40.u8_spec (values : Slice Std.U8)
    (hlen : values.length + 40 ≤ Usize.max) :
    merkle8526.pack_basic_40 U8.Insts.Libssz_merkleMerkle8526TypesBasic40 values ⦃ r =>
      ∃ v, r = .Ok v ∧ chunksOf v.val = Eip8526.packBytes40 (bytes values.val) ⦄ := by
  apply WP.spec_mono (pack_basic_40.spec_generic _ (fun x => (core.num.U8.to_le_bytes x).val)
    1#usize size_u8 (by decide) (by decide) (fun t s h => write_le_u8 t s (by simpa using h))
    (by simp) values hlen)
  rintro r ⟨ v, rfl, hv ⟩
  refine ⟨ v, rfl, ?_ ⟩
  rw [chunksOf_eq, hv]
  simp only [show (1#usize).val = 1 from rfl, show 40 / 1 = 40 from rfl]
  have hnode : basicNode (fun x => (core.num.U8.to_le_bytes x).val) values.val 40 =
      groupNode values.val 40 := by
    funext c
    simp [basicNode, groupNode, encU8_eq]
  rw [hnode]
  exact groups40_eq_packBytes40 values.val

/-- **Whole-element packing of `u8`**, against EthLib's `packBasic40` of `uint8` values. -/
theorem merkle8526.pack_basic_40.u8_basic_spec (values : Slice Std.U8)
    (hlen : values.length + 40 ≤ Usize.max) :
    merkle8526.pack_basic_40 U8.Insts.Libssz_merkleMerkle8526TypesBasic40 values ⦃ r =>
      ∃ v, r = .Ok v ∧ Eip8526.packBasic40 (.uint 1) (values.val.map fun x => .uint x.val) =
        .ok (chunksOf v.val) ⦄ := by
  apply WP.spec_mono (pack_basic_40.spec_generic _ (fun x => (core.num.U8.to_le_bytes x).val)
    1#usize size_u8 (by decide) (by decide) (fun t s h => write_le_u8 t s (by simpa using h))
    (by simp) values hlen)
  rintro r ⟨ v, rfl, hv ⟩
  refine ⟨ v, rfl, ?_ ⟩
  have hmap : (values.val.map fun x => Value.uint x.val) = (values.val.map (·.val)).map .uint := by
    simp
  rw [hmap, packBasic40_uint 1 (by decide) _ (by
    intro n hn; simp only [List.mem_map] at hn; obtain ⟨ x, _, rfl ⟩ := hn; scalar_tac),
    chunksOf_eq, hv]
  simp only [show (1#usize).val = 1 from rfl]
  rw [basicNodes_eq_packGroups40 _ values.val (40 / 1) (by decide)]
  congr 2
  simp only [List.map_map, Function.comp_def]
  congr 1
  funext x
  have h := core.num.U8.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h, Libssz.Proofs.bytes_toLEBytes 1 x.bv (by rfl)]
  rfl


/-- EthLib's `packBits40` packs the `⌈n / 8⌉` bytes of `packBits` into 40-byte chunks. -/
theorem packBytes40_packBits (bits : List Std.U8) (n : Nat) :
    Eip8526.packBytes40 (packBits (bitsOf bits n) ((n + 7) / 8)) =
      Eip8526.packBits40 (bitsOf bits n) := by
  unfold Eip8526.packBits40
  split
  · rename_i he
    have h0 : n = 0 := by
      have := Array.isEmpty_iff_size_eq_zero.mp he; simpa using this
    simp [h0, packBits, Eip8526.packBytes40, Eip8526.chunksForBytes40]
  · simp

/-- **`masked_bits`**: `InvalidEncoding` for a buffer shorter than `⌈num_bits / 8⌉` bytes;
otherwise EthLib's packing of the `num_bits` bits into bytes, so its 40-byte chunks are
`packBits40`. -/
theorem merkle8526.masked_bits.spec (bits : Slice Std.U8) (num_bits : Std.Usize) :
    merkle8526.masked_bits bits num_bits ⦃ r =>
      if bits.length < (num_bits.val + 7) / 8 then r = .Err .InvalidEncoding
      else ∃ v, r = .Ok v ∧
        bytes v.val = packBits (bitsOf bits.val num_bits.val) ((num_bits.val + 7) / 8) ∧
        Eip8526.packBytes40 (bytes v.val) = Eip8526.packBits40 (bitsOf bits.val num_bits.val) ⦄ := by
  by_cases hlt : bits.length < (num_bits.val + 7) / 8
  · apply WP.spec_mono (merkle8526.masked_bits.err_spec bits num_bits hlt)
    intro r hr; rw [ite_eq_left hlt]; exact hr
  · apply WP.spec_mono (merkle8526.masked_bits.ok_spec bits num_bits (by omega))
    rintro r ⟨ v, rfl, hvl, hv ⟩
    rw [ite_eq_right hlt]
    have hb := masked_eq_packBits bits.val num_bits.val v.val hvl
      (by simp only [Slice.length] at hlt; omega) hv
    exact ⟨ v, rfl, hb, by rw [hb, packBytes40_packBits] ⟩

/-- `hashTreeRoot8526` of a basic integer: its serialization, then zeros up to 40 bytes. -/
theorem hashTreeRoot8526_uint (w x : Nat) (hw : w ≤ 40) (hx : x < 2 ^ (8 * w)) :
    Eip8526.hashTreeRoot8526 (.uint w) (.uint x) =
      .ok (uintBytes w x ++ ⟨Array.replicate (40 - w) 0⟩) := by
  have hfit : uintFits w x = true := by simpa using hx
  have hsz : (uintBytes w x).size = w := by simp [uintBytes]
  have hd : depthFor 1 = 0 := depthFor_pow 0
  simp [Eip8526.hashTreeRoot8526, Desc.nesting, Eip8526.hashTreeRoot8526At,
    Eip8526.merkleLayout8526, Eip8526.fixedLeaf40, serialize, hfit, Eip8526.padToChunk40,
    Eip8526.layoutChunksWith40, Eip8526.merkleizeBoundedUnchecked40, hd,
    MerkleLayout.packing]
  simp only [Bind.bind, Except.bind, Functor.map, Except.map, hsz,
    show w ≤ Eip8526.bytesPerChunk40 from hw, ↓reduceIte, Leaves.count]
  unfold Eip8526.subtreeAt40
  simp


/-! ### Basic roots -/

private theorem setSlice!_zero_replicate {α : Type} (x : α) (l : List α) (n : Nat)
    (h : l.length ≤ n) :
    (List.replicate n x).setSlice! 0 l = l ++ List.replicate (n - l.length) x := by
  simp [List.setSlice!, Nat.min_eq_left h, List.drop_replicate]

/-- `basic_root` for a basic type of `w` bytes: its encoding, then zeros up to 40 bytes. -/
theorem basic_root.spec_generic {T : Type} (inst : merkle8526.types.Basic40 T)
    (enc : T → List Std.U8) (w : Std.Usize) (hsize : inst.SIZE = ok w) (hw40 : w.val ≤ 40)
    (hwrite : ∀ t (s : Slice Std.U8), s.length = w.val →
      inst.write_le t s ⦃ s' => s'.val = enc t ⦄)
    (henc : ∀ t, (enc t).length = w.val) (x : T) :
    merkle8526.types.basic_root inst x ⦃ n =>
      n.val = enc x ++ List.replicate (40 - w.val) 0#u8 ⦄ := by
  unfold merkle8526.types.basic_root
  rw [hsize]
  simp only [bind_ok]
  step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice merkle8526.ZERO_NODE_40
    { «end» := w } (by scalar_tac) as ⟨ s0, back, hs, hslen, hback ⟩
  step with hwrite x s0 (by simpa using hslen) as ⟨ s1, hs1 ⟩
  rw [hback, hs1, zero_node_val, setSlice!_zero_replicate _ _ _ (by rw [henc]; exact hw40), henc]

/-- **The root of a `uint8`** (`HashTreeRoot40` for `u8`): EthLib's `hashTreeRoot8526`. -/
@[step]
theorem U8.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40.spec
    (x : Std.U8) :
    U8.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 x ⦃ r =>
      ∃ n, r = .Ok n ∧ Eip8526.hashTreeRoot8526 (.uint 1) (.uint x.val) = .ok (bytes n.val) ⦄ := by
  unfold U8.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  step with basic_root.spec_generic _ (fun x => (core.num.U8.to_le_bytes x).val) 1#usize size_u8
    (by decide) (fun t s h => write_le_u8 t s (by simpa using h)) (by simp) x as ⟨ n, hn ⟩
  refine ⟨ n, rfl, ?_ ⟩
  have h := core.num.U8.to_le_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [hashTreeRoot8526_uint 1 x.val (by decide) (by scalar_tac), hn, Libssz.Proofs.bytes_append,
    bytes_replicate_zero, h, Libssz.Proofs.bytes_toLEBytes 1 x.bv (by rfl)]
  rfl

/-- **The root of a `uint16`** (`HashTreeRoot40` for `u16`): EthLib's `hashTreeRoot8526`. -/
@[step]
theorem U16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40.spec
    (x : Std.U16) :
    U16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 x ⦃ r =>
      ∃ n, r = .Ok n ∧ Eip8526.hashTreeRoot8526 (.uint 2) (.uint x.val) = .ok (bytes n.val) ⦄ := by
  unfold U16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  have hsz : merkle8526.types.Basic40.SIZE U16.Insts.Libssz_merkleMerkle8526TypesBasic40 =
      ok 2#usize := by
    dsimp only
    unfold U16.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl
  step with basic_root.spec_generic _ (fun x => (core.num.U16.to_le_bytes x).val) 2#usize hsz
    (by decide) (fun t s h => write_le_u16 t s (by simpa using h)) (by simp) x as ⟨ n, hn ⟩
  refine ⟨ n, rfl, ?_ ⟩
  rw [hashTreeRoot8526_uint 2 x.val (by decide) (by scalar_tac), hn, Libssz.Proofs.bytes_append,
    bytes_replicate_zero, bytes_u16]

/-- **The root of a `uint64`** (`HashTreeRoot40` for `u64`): EthLib's `hashTreeRoot8526`. -/
@[step]
theorem U64.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40.spec
    (x : Std.U64) :
    U64.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 x ⦃ r =>
      ∃ n, r = .Ok n ∧ Eip8526.hashTreeRoot8526 (.uint 8) (.uint x.val) = .ok (bytes n.val) ⦄ := by
  unfold U64.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  step with basic_root.spec_generic _ (fun x => (core.num.U64.to_le_bytes x).val) 8#usize size_u64
    (by decide) (fun t s h => write_le_u64 t s (by simpa using h)) (by simp) x as ⟨ n, hn ⟩
  refine ⟨ n, rfl, ?_ ⟩
  rw [hashTreeRoot8526_uint 8 x.val (by decide) (by scalar_tac), hn, Libssz.Proofs.bytes_append,
    bytes_replicate_zero, bytes_u64]

/-- **The root of a `uint128`** (`HashTreeRoot40` for `u128`): EthLib's `hashTreeRoot8526`. -/
@[step]
theorem U128.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40.spec
    (x : Std.U128) :
    U128.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 x ⦃ r =>
      ∃ n, r = .Ok n ∧ Eip8526.hashTreeRoot8526 (.uint 16) (.uint x.val) = .ok (bytes n.val) ⦄ := by
  unfold U128.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  step with basic_root.spec_generic _ (fun x => (core.num.U128.to_le_bytes x).val) 16#usize
    size_u128 (by decide) (fun t s h => write_le_u128 t s (by simpa using h)) (by simp) x
    as ⟨ n, hn ⟩
  refine ⟨ n, rfl, ?_ ⟩
  rw [hashTreeRoot8526_uint 16 x.val (by decide) (by scalar_tac), hn, Libssz.Proofs.bytes_append,
    bytes_replicate_zero, bytes_u128]

/-- **The root of a `uint256`** (`HashTreeRoot40` for `Uint256`): EthLib's `hashTreeRoot8526`;
the value is the 32 bytes read little-endian. -/
@[step]
theorem merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40.spec
    (x : merkle8526.types.Uint256) :
    merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 x
      ⦃ r => ∃ n, r = .Ok n ∧
        Eip8526.hashTreeRoot8526 (.uint 32) (.uint (uint256Val x)) = .ok (bytes n.val) ⦄ := by
  unfold
    merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  step with basic_root.spec_generic _ encU256 32#usize size_u256 (by decide) write_le_u256'
    encU256_length x as ⟨ n, hn ⟩
  refine ⟨ n, rfl, ?_ ⟩
  have hlt := leValue_lt (x : Std.Array Std.U8 32#usize).val
  rw [hashTreeRoot8526_uint 32 (uint256Val x) (by decide) (by simpa [uint256Val] using hlt), hn,
    Libssz.Proofs.bytes_append, bytes_replicate_zero, bytes_encU256]

/-! ### The wrappers of `verif_example_8526.rs` -/

/-- `verif_example_8526::pack_bytes` is `pack_bytes_40`. -/
@[step]
theorem verif_example_8526.pack_bytes.spec (data : Slice Std.U8) :
    verif_example_8526.pack_bytes data ⦃ r =>
      ∃ v, r = .Ok v ∧ chunksOf v.val = Eip8526.packBytes40 (bytes data.val) ⦄ := by
  unfold verif_example_8526.pack_bytes
  exact merkle8526.pack_bytes_40.spec data

/-- `verif_example_8526::pack_bits` is `pack_bits_40`. -/
@[step]
theorem verif_example_8526.pack_bits.spec (bits : Slice Std.U8) (num_bits : Std.Usize) :
    verif_example_8526.pack_bits bits num_bits ⦃ r =>
      if bits.length < (num_bits.val + 7) / 8 then r = .Err .InvalidEncoding
      else ∃ v, r = .Ok v ∧
        chunksOf v.val = Eip8526.packBits40 (bitsOf bits.val num_bits.val) ⦄ := by
  unfold verif_example_8526.pack_bits
  exact merkle8526.pack_bits_40.spec bits num_bits

/-- **`verif_example_8526::pack_u64`**: `uint64` values, five to a chunk (EthLib's
`packBasic40`). -/
@[step]
theorem verif_example_8526.pack_u64.spec (values : Slice Std.U64)
    (hlen : values.length + 40 ≤ Usize.max) :
    verif_example_8526.pack_u64 values ⦃ r =>
      ∃ v, r = .Ok v ∧ Eip8526.packBasic40 (.uint 8) (values.val.map fun x => .uint x.val) =
        .ok (chunksOf v.val) ⦄ := by
  unfold verif_example_8526.pack_u64
  exact merkle8526.pack_basic_40.u64_spec values hlen

/-- **`verif_example_8526::pack_u128`**: `uint128` values, two to a chunk, then 8 zero bytes
(EthLib's `packBasic40`). -/
@[step]
theorem verif_example_8526.pack_u128.spec (values : Slice Std.U128)
    (hlen : values.length + 40 ≤ Usize.max) :
    verif_example_8526.pack_u128 values ⦃ r =>
      ∃ v, r = .Ok v ∧ Eip8526.packBasic40 (.uint 16) (values.val.map fun x => .uint x.val) =
        .ok (chunksOf v.val) ⦄ := by
  unfold verif_example_8526.pack_u128
  exact merkle8526.pack_basic_40.u128_spec values hlen

/-- **`verif_example_8526::pack_u256`**: `uint256` values, one to a chunk, then 8 zero bytes
(EthLib's `packBasic40`). -/
@[step]
theorem verif_example_8526.pack_u256.spec (values : Slice merkle8526.types.Uint256)
    (hlen : values.length + 40 ≤ Usize.max) :
    verif_example_8526.pack_u256 values ⦃ r =>
      ∃ v, r = .Ok v ∧
        Eip8526.packBasic40 (.uint 32) (values.val.map fun x => .uint (uint256Val x)) =
          .ok (chunksOf v.val) ⦄ := by
  unfold verif_example_8526.pack_u256
  exact merkle8526.pack_basic_40.u256_spec values hlen

end Libssz.Eip8526
