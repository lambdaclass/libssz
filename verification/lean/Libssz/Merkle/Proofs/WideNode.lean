module
public import Libssz.Merkle.Proofs.Kernel
public import Libssz.Merkle.Proofs.Lanes
public import Libssz.Proofs.StdSpecs
@[expose] public section

/-!
# How the wide kernels read and write nodes

The functions of `x86.rs` that `avx2.rs` and `avx512.rs` share: a node of the group (or
`zero_hash`, past the end), one of its halves as a vector, and a node from two vectors. Also what
both proofs say of one lane: the words of a pair, and a layer written up to some parent.
-/

open Aeneas Aeneas.Std Result
open EthLib.Cryptography.Hash.Sha256
open libssz_merkle
open Libssz.Proofs (byte bytes)
open Libssz.Merkle.Wide (lane swapWord swapOrder)

namespace Libssz.Merkle

/-! ## Reading -/

/-- Node `i` of the group, or `zero` past the end. -/
def nodeAt (nodes : List Node) (zero : Node) (i : Nat) : Node := nodes[i]?.getD zero

@[step]
theorem node_at.spec (nodes : Slice Node) (i : Std.Usize) (zero : Node) :
    x86.node_at nodes i zero ⦃ r => r = nodeAt nodes.val zero i.val ⦄ := by
  unfold x86.node_at
  dsimp only
  split
  · step as ⟨ r, hr ⟩
    rw [nodeAt, getElem?_of_eq nodes.val i.val i.val (by scalar_tac) r hr rfl]
    rfl
  · simp only [WP.spec_ok]
    rw [nodeAt, List.getElem?_eq_none (by scalar_tac)]
    rfl

/-- Word `l` of the half, once its bytes are swapped, is the big-endian word of the node. -/
def IsHalf (v : M128) (d : Node) (half : Nat) : Prop :=
  ∀ l, l < 4 → swapWord (lane v l) = wordAt (d.val.map byte) (16 * half + 4 * l)

@[step]
theorem half_of.spec (d : Node) (half : Std.Usize) (h : half.val < 2) :
    x86.half_of d half ⦃ r => IsHalf r d half.val ⦄ := by
  have hd : d.val.length = 32 := by scalar_tac
  unfold x86.half_of
  simp only [lift, bind_ok]
  unfold core.slice.Slice.as_chunks StdModel.as_chunks
  have hN : ¬ ((16#usize).val = 0) := by decide
  simp only [hN, ↓reduceIte, bind_ok]
  step as ⟨ a, ha ⟩
  · simp [Slice.length]; omega
  · have hav : a.val = (d.val.drop (16 * half.val)).take 16 := by
      have h01 : half.val = 0 ∨ half.val = 1 := by omega
      rw [ha]
      rcases h01 with h0 | h0 <;> simp [StdModel.chunk, h0]
    simp only [x86.load_bytes, WP.spec_ok]
    intro l hl
    rw [Wide.swap_load _ _ hl]
    have hb : ∀ j, j < 16 → UInt8.ofBitVec (a.val[j]?.getD 0#u8).bv =
        (d.val.map byte)[16 * half.val + j]?.getD 0 := by
      intro j hj
      rw [getD_map_byte _ _ (by omega), hav, List.getElem?_take_of_lt hj, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    simp only [wordAt, Nat.add_assoc]

/-! ## Writing -/

theorem copy_from_slice_eq' {α : Type} (ci : core.marker.Copy α) (s0 s1 : Slice α)
    (h : s0.length = s1.length) : core.slice.Slice.copy_from_slice ci s0 s1 = ok s1 := by
  unfold core.slice.Slice.copy_from_slice
  have : s0.len = s1.len := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, Slice.length] using h
  simp [this]

/-- The four words of `s` that a half of the digest holds, with their bytes swapped. -/
def IsSwapped (v : M128) (w0 w1 w2 w3 : UInt32) : Prop :=
  lane v 0 = swapWord w0 ∧ lane v 1 = swapWord w1 ∧ lane v 2 = swapWord w2 ∧
    lane v 3 = swapWord w3

/-- The sixteen bytes that `store_bytes` leaves. -/
def storedBytes (v : M128) : List Std.U8 :=
  List.ofFn fun i : Fin 16 => ⟨(store_bytes v i.val).toBitVec⟩

theorem storedBytes_length (v : M128) : (storedBytes v).length = 16 := by simp [storedBytes]

theorem storedBytes_map (v : M128) (w0 w1 w2 w3 : UInt32) (h : IsSwapped v w0 w1 w2 w3) :
    (storedBytes v).map byte = wordBytes w0 ++ wordBytes w1 ++ wordBytes w2 ++ wordBytes w3 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hb : ∀ i, (hi : i < 16) →
      store_bytes v i = Wide.wordByte (lane v (i / 4)) (i % 4) := by
    intro i hi
    rw [store_bytes, Intrinsics.byte, Wide.wordByte, Wide.lane_eq _ _ (by omega)]
    simp only [Fin.getElem_fin, show i / 4 % 4 = i / 4 by omega]
  have he : (storedBytes v).map byte = List.ofFn fun i : Fin 16 => store_bytes v i.val := by
    rw [storedBytes, List.map_ofFn]
    rfl
  rw [he]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_succ, Fin.val_zero, Nat.zero_add,
    Nat.reduceAdd]
  simp (disch := decide) only [hb, Nat.reduceDiv, Nat.reduceMod, h0, h1, h2, h3]
  simp only [Wide.swap_store _ _ (by decide : 0 < 4), Wide.swap_store _ _ (by decide : 1 < 4),
    Wide.swap_store _ _ (by decide : 2 < 4), Wide.swap_store _ _ (by decide : 3 < 4), wordBytes]
  rfl

@[step]
theorem node.spec (first last : M128) (s : State)
    (h : IsSwapped first s.a s.b s.c s.d ∧ IsSwapped last s.e s.f s.g s.h) :
    x86.node first last ⦃ r => bytes r.val = (digest s).data ⦄ := by
  unfold x86.node
  simp only [x86.store_bytes, bind_ok, lift]
  step as ⟨ s0, back0, hs0, hl0, hb0 ⟩
  rw [copy_from_slice_eq' _ _ _ (by simp [hl0])]
  simp only [bind_ok]
  step as ⟨ s1, back1, hs1, hl1, hb1 ⟩
  rw [copy_from_slice_eq' _ _ _ (by simp [hl1])]
  simp only [bind_ok, WP.spec_ok, hb1, hb0]
  have hl : ∀ l a b : List Std.U8, l.length = 32 → a.length = 16 → b.length = 16 →
      (l.setSlice! 0 a).setSlice! 16 b = a ++ b := by
    intro l a b h32 ha hb
    have ta : a.take 16 = a := List.take_of_length_le (by omega)
    have tb : b.take 16 = b := List.take_of_length_le (by omega)
    simp [List.setSlice!, h32, ha, hb, ta, tb]
  show bytes ((_ : List Std.U8).setSlice! _ _) = _
  erw [hl _ (storedBytes first) (storedBytes last) (by simp) (storedBytes_length _)
    (storedBytes_length _)]
  rw [bytes, List.map_append, storedBytes_map _ _ _ _ _ h.1, storedBytes_map _ _ _ _ _ h.2]
  rfl

end Libssz.Merkle
