module
public import Libssz.Eip8526.Proofs.Roots
public import Libssz.Eip8526.Proofs.MixIn
@[expose] public section

/-!
# The roots of the bitfield examples and of list D, and their binding

`merkleize_bytes_40` packs bytes and hashes the tree of the chunks; `merkleize_bits_40` first
keeps the bytes of the `num_bits` bits, with the bits past them cleared. On top of them:

* vector C of the EIP, `Bitvector[577]` (`bitvector_c_root`): the 73 bytes hold 584 bits, of
  which the last 7 are not part of the value;
* `Bitlist[600]` (`bitlist_root`), whose length the entry point checks;
* vector D of the EIP, `List[ByteVector[80], 4]` (`list_d_root`): the root of each item, a tree
  of 4 leaves, then the length.

Each root is EthLib's `hashTreeRoot8526` of the same value. For the bitfields, the value is the
sequence of bits (`bitsOf`): bytes that differ only past the last bit give the same root, so the
binding theorems conclude that the bit sequences are equal, not the buffers.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-! ## Chunk counts -/

/-- **`chunk_count_bytes_40`**: `ceil(n / 40)`. -/
@[step]
theorem merkle8526.chunk_count_bytes_40.spec (n : Std.Usize) :
    merkle8526.chunk_count_bytes_40 n ⦃ r => r.val = (n.val + 39) / 40 ⦄ := by
  unfold merkle8526.chunk_count_bytes_40
  apply WP.spec_mono (merkle8526.ceil_div.spec n 40#usize (by decide))
  intro r hr
  simp at hr
  omega

/-- **`chunk_count_bits_40`**: `ceil(n / 320)`. -/
@[step]
theorem merkle8526.chunk_count_bits_40.spec (n : Std.Usize) :
    merkle8526.chunk_count_bits_40 n ⦃ r => r.val = (n.val + 319) / 320 ⦄ := by
  unfold merkle8526.chunk_count_bits_40
  have h320 : merkle8526.BITS_PER_CHUNK_40 = 320#usize := by
    unfold merkle8526.BITS_PER_CHUNK_40; rfl
  rw [h320]
  apply WP.spec_mono (merkle8526.ceil_div.spec n 320#usize (by decide))
  intro r hr
  simp at hr
  omega

/-! ## EthLib's packed chunks -/

theorem packBytes40_size40 (data : Bytes) :
    (Eip8526.packBytes40 data).size = (data.size + 39) / 40 := by
  simp [Eip8526.packBytes40, Eip8526.chunksForBytes40]

theorem packBits40_size40 (d : Array Bool) :
    (Eip8526.packBits40 d).size = (d.size + 319) / 320 := by
  unfold Eip8526.packBits40
  split
  · rename_i h
    simp only [Array.isEmpty_iff_size_eq_zero] at h
    simp [h]
  · rw [packBytes40_size40]
    simp only [packBits, ByteArray.size, Array.size_ofFn]
    omega

/-- `merkleizeBounded40` is the unchecked tree when every chunk has 40 bytes. -/
theorem merkleizeBounded40_eq_unchecked40 {c : Array Bytes}
    (hw : ∀ x ∈ c.toList, x.size = Eip8526.bytesPerChunk40) (limit : Option Nat) :
    Eip8526.merkleizeBounded40 c limit = Eip8526.merkleizeBoundedUnchecked40 c limit := by
  have h : Eip8526.checkChunks40 c.toList = .ok () := Eip8526.checkChunks40_ok_iff.mpr hw
  simp only [Eip8526.merkleizeBounded40, h]
  rfl

/-- The unchecked tree of chunks that fit the capacity. -/
theorem merkleizeBoundedUnchecked40_fits {c : Array Bytes} {cap : Nat} (h : c.size ≤ cap) :
    Eip8526.merkleizeBoundedUnchecked40 c (some cap) =
      .ok (Eip8526.subtreeAt40 c (depthFor cap) 0) := by
  have : ¬ cap < c.size := by omega
  simp [Eip8526.merkleizeBoundedUnchecked40, this, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A Rust result that agrees with the tree of 40-byte chunks that fit is that tree's root. -/
theorem agrees40_fits {r : core.result.Result Node merkle8526.Merkle40Error} {c : Array Bytes}
    {cap : Nat} (hw : ∀ x ∈ c.toList, x.size = Eip8526.bytesPerChunk40) (hc : c.size ≤ cap)
    (h : Agrees40 r (Eip8526.merkleizeBounded40 c (some cap))) :
    ∃ root, r = .Ok root ∧
      Eip8526.merkleizeBoundedUnchecked40 c (some cap) = .ok (bytes root.val) := by
  rw [merkleizeBounded40_eq_unchecked40 hw] at h
  obtain ⟨root, hr, hx⟩ := agrees40_ok h (merkleizeBoundedUnchecked40_fits hc)
  exact ⟨root, hr, by rw [merkleizeBoundedUnchecked40_fits hc, hx]⟩

/-- `mixInLength40` of a node is `mixIn40` with the length word. -/
theorem mixInLength40_node {root : Node} {n : Nat} {out : Bytes}
    (h : Eip8526.mixInLength40 (bytes root.val) n = .ok out) :
    ∃ w, Eip8526.lengthWord40 n = .ok w ∧ out = Eip8526.mixIn40 (bytes root.val) w := by
  have hc : Eip8526.checkChunk40 (bytes root.val) = .ok () :=
    Eip8526.checkChunk40_ok_iff.mpr (by simp)
  unfold Eip8526.mixInLength40 at h
  cases hw : Eip8526.lengthWord40 n with
  | error e => simp [hc, hw, Bind.bind, Except.bind] at h
  | ok w =>
    simp [hc, hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    exact ⟨w, rfl, h.symm⟩

/-! ## Byte and bit trees -/

/-- **`merkleize_bytes_40`**: the tree of `packBytes40` of the bytes, as `merkleize_40`. -/
@[step]
theorem merkle8526.merkleize_bytes_40.spec (data : Slice Std.U8) (limit : Option Std.Usize) :
    merkle8526.merkleize_bytes_40 data limit ⦃ r =>
      Agrees40 r (Eip8526.merkleizeBounded40 (Eip8526.packBytes40 (bytes data.val))
        (limit.map (·.val))) ∧
      ∀ e, r = .Err e → e = .ChunkCountExceedsLimit ⦄ := by
  unfold merkle8526.merkleize_bytes_40
  step with merkle8526.pack_bytes_40.spec data as ⟨ r, v, hr, hv ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with merkle8526.merkleize_40.spec as ⟨ r2, hagree, herr ⟩
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  rw [hd, hv] at hagree
  exact ⟨hagree, herr⟩

/-- **`merkleize_bits_40`**: `InvalidEncoding` when the buffer is shorter than the bits, and
otherwise the tree of `packBits40` of the `num_bits` bits, as `merkleize_40`. -/
@[step]
theorem merkle8526.merkleize_bits_40.spec (bits : Slice Std.U8) (num_bits : Std.Usize)
    (limit : Option Std.Usize) :
    merkle8526.merkleize_bits_40 bits num_bits limit ⦃ r =>
      if bits.length < (num_bits.val + 7) / 8 then r = .Err .InvalidEncoding
      else Agrees40 r (Eip8526.merkleizeBounded40
          (Eip8526.packBits40 (bitsOf bits.val num_bits.val)) (limit.map (·.val))) ∧
        ∀ e, r = .Err e → e = .ChunkCountExceedsLimit ⦄ := by
  unfold merkle8526.merkleize_bits_40
  step with merkle8526.masked_bits.spec bits num_bits as ⟨ r, hr ⟩
  by_cases hlt : bits.length < (num_bits.val + 7) / 8
  · simp only [hlt, ↓reduceIte] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte] at hr
    obtain ⟨v, rfl, _, hpk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with merkle8526.merkleize_bytes_40.spec as ⟨ r2, hagree, herr ⟩
    have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    rw [hd, hpk] at hagree
    simp only [hlt, ↓reduceIte]
    exact ⟨hagree, herr⟩


/-! ## Vector C: `Bitvector[577]` -/

/-- **Vector C**: the root of the 577 bits of the 73 bytes, the 7 bits past them ignored. -/
@[step]
theorem verif_example_8526.bitvector_c_root.spec (bits : Array Std.U8 73#usize) :
    verif_example_8526.bitvector_c_root bits ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.bitVector 577) (.bits (bitsOf bits.val 577)) =
        .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.bitvector_c_root
  simp only [lift, bind_ok]
  step with merkle8526.chunk_count_bits_40.spec as ⟨ i, hi ⟩
  apply WP.spec_mono (merkle8526.merkleize_bits_40.spec _ _ _)
  intro r hr
  have hs : (Array.to_slice bits).val = bits.val := by simp [Array.to_slice]
  have hlen : ¬ (Array.to_slice bits).length < ((577#usize).val + 7) / 8 := by
    simp [Slice.length, hs]
  simp only [hlen, ↓reduceIte] at hr
  simp only [hs, Option.map_some] at hr
  obtain ⟨hagree, _⟩ := hr
  have hi2 : i.val = 2 := by simp at hi; omega
  have h577 : (577#usize).val = 577 := rfl
  rw [hi2, h577] at hagree
  obtain ⟨root, hroot, hx⟩ := agrees40_fits (Eip8526.packBits40_width _)
    (by rw [packBits40_size40, bitsOf_size]) hagree
  refine ⟨root, hroot, ?_⟩
  rw [htr_bitVector (bitsOf_size _ _), show Eip8526.chunksForBits40 577 = 2 from rfl, hx]

/-- **Binding of vector C**: two buffers with the same root hold the same 577 bits, or their
commitment trees give an 80-byte collision. -/
theorem verif_example_8526.bitvector_c_root.binding {a b : Array Std.U8 73#usize} {root : Node}
    (ha : verif_example_8526.bitvector_c_root a = ok (.Ok root))
    (hb : verif_example_8526.bitvector_c_root b = ok (.Ok root)) :
    bitsOf a.val 577 = bitsOf b.val 577 ∨
      Collides40 (.bitVector 577) (.bits (bitsOf a.val 577)) (.bits (bitsOf b.val 577)) := by
  have sa := verif_example_8526.bitvector_c_root.spec a
  have sb := verif_example_8526.bitvector_c_root.spec b
  rw [ha, WP.spec_ok] at sa
  rw [hb, WP.spec_ok] at sb
  obtain ⟨_, h1, hh1⟩ := sa
  obtain ⟨_, h2, hh2⟩ := sb
  cases h1; cases h2
  exact binding_transfer (toV := Value.bits) (fun _ _ h => by injection h) bitvecC_wf
    (.bitVector (bitsOf_size _ _)) (.bitVector (bitsOf_size _ _)) hh1 hh2

/-! ## `Bitlist[600]` -/

/-- **`Bitlist[600]`**: `LengthExceedsLimit` past 600 bits, `InvalidEncoding` for a buffer
shorter than the bits, and otherwise the root of the bits with their number mixed in. -/
@[step]
theorem verif_example_8526.bitlist_root.spec (bits : Slice Std.U8) (num_bits : Std.Usize) :
    verif_example_8526.bitlist_root bits num_bits ⦃ r =>
      if 600 < num_bits.val then r = .Err .LengthExceedsLimit
      else if bits.length < (num_bits.val + 7) / 8 then r = .Err .InvalidEncoding
      else ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 (.bitList 600) (.bits (bitsOf bits.val num_bits.val)) =
          .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.bitlist_root
  by_cases hover : 600 < num_bits.val
  · have : num_bits > 600#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, hover]
  · have : ¬ num_bits > 600#usize := by scalar_tac
    simp only [this, ↓reduceIte, hover]
    step with merkle8526.chunk_count_bits_40.spec as ⟨ i, hi ⟩
    apply WP.spec_bind (merkle8526.merkleize_bits_40.spec bits num_bits _)
    intro r hr
    by_cases hlt : bits.length < (num_bits.val + 7) / 8
    · simp only [hlt, ↓reduceIte] at hr ⊢
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    · simp only [hlt, ↓reduceIte, Option.map_some] at hr ⊢
      obtain ⟨hagree, _⟩ := hr
      have hi2 : i.val = 2 := by simp at hi; omega
      rw [hi2] at hagree
      obtain ⟨val, hval, hx⟩ := agrees40_fits (Eip8526.packBits40_width _)
        (by rw [packBits40_size40, bitsOf_size]; omega) hagree
      subst hval
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with merkle8526.mix_in_length_40.spec as ⟨ out, hout ⟩
      obtain ⟨w, hw, hwo⟩ := mixInLength40_node hout
      refine ⟨out, rfl, ?_⟩
      have hsz : (bitsOf bits.val num_bits.val).size ≤ 600 := by rw [bitsOf_size]; omega
      rw [htr_bitList hsz (by rw [bitsOf_size]; exact hw),
        show Eip8526.chunksForBits40 600 = 2 from rfl, hx, hwo]
      rfl

/-- **Binding of `Bitlist[600]`**: two bitlists with the same root are the same bits (so of the
same length), or their commitment trees give an 80-byte collision. -/
theorem verif_example_8526.bitlist_root.binding {a b : Slice Std.U8} {na nb : Std.Usize}
    {root : Node}
    (ha : verif_example_8526.bitlist_root a na = ok (.Ok root))
    (hb : verif_example_8526.bitlist_root b nb = ok (.Ok root)) :
    bitsOf a.val na.val = bitsOf b.val nb.val ∨
      Collides40 (.bitList 600) (.bits (bitsOf a.val na.val)) (.bits (bitsOf b.val nb.val)) := by
  have root_of : ∀ (s : Slice Std.U8) (n : Std.Usize),
      verif_example_8526.bitlist_root s n = ok (.Ok root) →
      n.val ≤ 600 ∧ Eip8526.hashTreeRoot8526 (.bitList 600) (.bits (bitsOf s.val n.val)) =
        .ok (bytes root.val) := by
    intro s n h
    have sp := verif_example_8526.bitlist_root.spec s n
    rw [h, WP.spec_ok] at sp
    split at sp
    · cases sp
    · split at sp
      · cases sp
      · obtain ⟨_, h1, hh⟩ := sp
        cases h1
        exact ⟨by omega, hh⟩
  obtain ⟨la, hha⟩ := root_of a na ha
  obtain ⟨lb, hhb⟩ := root_of b nb hb
  exact binding_transfer (toV := Value.bits) (fun _ _ h => by injection h) bitList_wf
    (.bitList (by rw [bitsOf_size]; exact la)) (.bitList (by rw [bitsOf_size]; exact lb)) hha hhb


/-! ## Vector D: `List[ByteVector[80], 4]` -/

/-- The root of one item of list D: the tree of its two chunks. -/
theorem item_root_80 {a : Array Std.U8 80#usize} {c : Std.Usize} (hc : c.val = 2)
    {r : core.result.Result Node merkle8526.Merkle40Error}
    (h : Agrees40 r (Eip8526.merkleizeBounded40 (Eip8526.packBytes40 (bytes a.val)) (some c.val))) :
    ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.byteVector 80) (.bytes (bytes a.val)) = .ok (bytes root.val) := by
  have h80 : (bytes a.val).size = 80 := by simp
  rw [hc] at h
  obtain ⟨root, hr, hx⟩ := agrees40_fits (Eip8526.packBytes40_mem_size _)
    (by rw [packBytes40_size40, h80]) h
  exact ⟨root, hr, by rw [htr_byteVector h80, show Eip8526.chunksForBytes40 80 = 2 from rfl, hx]⟩

/-- The loop of `list_d_root`: after `i` items, `roots` holds their roots. -/
theorem list_d_root_loop.spec (items : Slice (Array Std.U8 80#usize))
    (roots : alloc.vec.Vec Node) (i : Std.Usize) (hi : i.val ≤ items.length)
    (h4 : items.length ≤ 4) (hrl : roots.val.length = i.val)
    (hroots : ((items.val.take i.val).map fun b => bytes b.val).mapM
        (fun d => Eip8526.hashTreeRoot8526 (.byteVector 80) (.bytes d)) =
      .ok (roots.val.map fun n => bytes n.val)) :
    verif_example_8526.list_d_root_loop items roots i ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.list (.byteVector 80) 4)
        (.seq (items.val.map fun b => .bytes (bytes b.val))) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.list_d_root_loop
  dsimp only
  spec_split
  · rename_i hlt
    step as ⟨ a, ha ⟩
    simp only [lift, bind_ok]
    step with merkle8526.chunk_count_bytes_40.spec as ⟨ c, hc ⟩
    step with merkle8526.merkleize_bytes_40.spec as ⟨ r, hagree, _ ⟩
    have hs : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
    have hc2 : c.val = 2 := by simp at hc; omega
    rw [hs, Option.map_some] at hagree
    obtain ⟨root, hr, hroot⟩ := item_root_80 hc2 hagree
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hol : roots.val.length < Usize.max := by rw [hrl]; scalar_tac
    step with alloc.vec.Vec.push_spec roots root hol as ⟨ roots1, hroots1 ⟩
    step as ⟨ i3, hi3 ⟩
    apply list_d_root_loop.spec items roots1 i3 (by scalar_tac) h4
      (by rw [hroots1, hi3]; simp [hrl])
    have hil : i.val < items.val.length := by scalar_tac
    rw [hroots1, hi3, List.take_add_one, List.getElem?_eq_getElem hil, ← ha]
    simp only [Option.toList_some, List.map_append, List.mapM_append, hroots, List.map_cons,
      List.map_nil, List.mapM_cons, List.mapM_nil, hroot]
    rfl
  · rename_i hge
    have hall : items.val.take i.val = items.val :=
      List.take_of_length_le (by scalar_tac)
    rw [hall] at hroots
    have hlen : roots.val.length = items.length := by
      rw [hrl]; simp only [Slice.length]; scalar_tac
    step with merkle8526.merkleize_40.spec as ⟨ r2, hagree, _ ⟩
    have hd : (alloc.vec.Vec.deref roots).val = roots.val := by simp [alloc.vec.Vec.deref]
    rw [hd, Option.map_some, merkleizeBounded40_nodes] at hagree
    have hcs : (chunksOf roots.val).size ≤ 4 := by rw [chunksOf_size, hlen]; exact h4
    have hfit := merkleizeBoundedUnchecked40_fits hcs
    obtain ⟨val, hval, hx⟩ := agrees40_ok hagree hfit
    subst hval
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with merkle8526.mix_in_length_40.spec as ⟨ out, hout ⟩
    obtain ⟨w, hw, hwo⟩ := mixInLength40_node hout
    refine ⟨out, rfl, ?_⟩
    have hmap : (items.val.map fun b => Value.bytes (bytes b.val)) =
        (items.val.map fun b => bytes b.val).map Value.bytes := by simp
    rw [hmap, htr_listD (by simpa using h4) hroots (by simpa using hw)]
    have hc : (roots.val.map fun n => bytes n.val).toArray = chunksOf roots.val := rfl
    rw [hc, hfit, hx, hwo]
    rfl
termination_by items.length - i.val
decreasing_by scalar_decr_tac

/-- **Vector D**: `LengthExceedsLimit` past 4 items, and otherwise the root of the roots of the
items, in a tree of 4 leaves, with the length mixed in. -/
@[step]
theorem verif_example_8526.list_d_root.spec (items : Slice (Array Std.U8 80#usize)) :
    verif_example_8526.list_d_root items ⦃ r =>
      if 4 < items.length then r = .Err .LengthExceedsLimit
      else ∃ root, r = .Ok root ∧ Eip8526.hashTreeRoot8526 (.list (.byteVector 80) 4)
        (.seq (items.val.map fun b => .bytes (bytes b.val))) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.list_d_root
  by_cases h4 : 4 < items.length
  · have : Slice.len items > 4#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, h4]
  · have : ¬ Slice.len items > 4#usize := by scalar_tac
    simp only [this, ↓reduceIte, h4]
    exact list_d_root_loop.spec items (alloc.vec.Vec.new Node) 0#usize (by simp) (by omega)
      (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]; rfl)

/-- List D as a `Value`. -/
def listDV (items : Slice (Array Std.U8 80#usize)) : Value :=
  .seq (items.val.map fun b => .bytes (bytes b.val))

theorem listDV_inj (s t : Slice (Array Std.U8 80#usize)) (h : listDV s = listDV t) : s = t := by
  unfold listDV at h
  injection h with h
  refine Slice.ext s t (map_inj (f := fun b : Array Std.U8 80#usize => Value.bytes (bytes b.val))
    (fun x y hxy => ?_) h)
  injection hxy with hxy
  exact Aeneas.Std.Array.ext x y (Verify.bytes_inj hxy)

/-- **Binding of vector D**: two lists with the same root are equal, or their commitment trees
give an 80-byte collision. -/
theorem verif_example_8526.list_d_root.binding {a b : Slice (Array Std.U8 80#usize)}
    {root : Node}
    (ha : verif_example_8526.list_d_root a = ok (.Ok root))
    (hb : verif_example_8526.list_d_root b = ok (.Ok root)) :
    a = b ∨ Collides40 (.list (.byteVector 80) 4) (listDV a) (listDV b) := by
  have root_of : ∀ s : Slice (Array Std.U8 80#usize),
      verif_example_8526.list_d_root s = ok (.Ok root) →
      Fits (.list (.byteVector 80) 4) (listDV s) ∧
        Eip8526.hashTreeRoot8526 (.list (.byteVector 80) 4) (listDV s) = .ok (bytes root.val) := by
    intro s h
    have sp := verif_example_8526.list_d_root.spec s
    rw [h, WP.spec_ok] at sp
    split at sp
    · cases sp
    · rename_i h4
      obtain ⟨_, h1, hh⟩ := sp
      cases h1
      refine ⟨.list (by simp only [List.length_map]; simp only [Slice.length] at h4; omega) ?_, hh⟩
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact .byteVector (by simp)
  obtain ⟨fa, hha⟩ := root_of a ha
  obtain ⟨fb, hhb⟩ := root_of b hb
  exact binding_transfer listDV_inj listD_wf fa fb hha hhb

end Libssz.Eip8526
