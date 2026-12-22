module
public import Aeneas
@[expose] public section

/-!
# Hand-written models of the `ethereum-types` functions that libssz calls

With the `ethereum_types` feature, libssz encodes, decodes and hashes the hashes `H32` … `H520`
(crate `fixed-hash` 0.8) and the integers `U64` … `U512` (crate `uint` 0.10). Charon translates
their types: a hash `Hn` is its array of `n` bytes, and an integer is its array of 64-bit limbs,
the least significant first. It does not translate the five functions libssz calls on them, so
Aeneas leaves them as holes. Here is what we **assume** they do, following their source code.
This file is part of the trusted computing base: the theorems talk about these definitions.

* `Hn::as_bytes(&self)` is `&self.0`: the bytes of the hash.
* `Hn::as_fixed_bytes(&self)` is `&self.0` too, as an array; `ssz-merkle` calls it.
* `Hn::from_slice(src)` asserts `src.len() == n`, then copies the bytes.
* `Un::to_little_endian(&self)` writes each limb in 8 little-endian bytes, the least
  significant limb first.
* `Un::from_little_endian(slice)` asserts `slice.len() ≤ 8 · k`, pads the bytes with zeros to
  `8 · k`, and reads each group of 8 bytes as a little-endian limb.

A failed assertion panics in Rust, and is `fail .panic` here.

`to_little_endian` takes the output length `M` and a proof that `M = 8 · k`: the external
declarations fix `M`, and their `by rfl` checks `M = 8 · k` against the type.
-/

open Aeneas Aeneas.Std Result

namespace Libssz.EthTypesModel

/-- `Hn::as_bytes`: the bytes of the hash, as a slice. -/
def as_bytes {N : Std.Usize} (h : Array Std.U8 N) : Result (Slice Std.U8) :=
  ok h.to_slice

/-- `Hn::as_fixed_bytes`: the bytes of the hash, as an array. -/
def as_fixed_bytes {N : Std.Usize} (h : Array Std.U8 N) : Result (Array Std.U8 N) :=
  ok h

/-- `Hn::from_slice`: the bytes of `s` as a hash; panics unless `s` has `N` bytes. -/
def from_slice (N : Std.Usize) (s : Slice Std.U8) : Result (Array Std.U8 N) :=
  if h : s.length = N.val then ok (Array.make N s.val h) else fail .panic

/-- The 8 little-endian bytes of a limb. -/
def limbBytes (w : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes w).val

theorem flatMap_limbBytes_length (l : List Std.U64) :
    (l.flatMap limbBytes).length = 8 * l.length := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, limbBytes,
      Array.length_eq]
    simp
    omega

/-- `Un::to_little_endian`: the bytes of each limb, the least significant limb first. `M` is
`8 · K`, the size of the array the Rust function returns. -/
def to_little_endian {K : Std.Usize} (M : Std.Usize) (hM : M.val = 8 * K.val)
    (x : Array Std.U64 K) : Result (Array Std.U8 M) :=
  ok (Array.make M (x.val.flatMap limbBytes)
    (by rw [flatMap_limbBytes_length, Array.length_eq, hM]))

/-- Bytes `8 i` to `8 i + 7` of `l`, padded with zeros past its end. -/
def window (l : List Std.U8) (i : Nat) : Array Std.U8 8#usize :=
  Array.make 8#usize (((l ++ List.replicate (8 * i + 8) 0#u8).drop (8 * i)).take 8)
    (by simp; omega)

/-- `Un::from_little_endian`: limb `i` is bytes `8 i` to `8 i + 7` of `s` read in little
endian, with zeros past the end of `s`; panics if `s` has more than `8 · K` bytes. -/
def from_little_endian (K : Std.Usize) (s : Slice Std.U8) : Result (Array Std.U64 K) :=
  if s.length ≤ 8 * K.val then
    ok (Array.make K (List.ofFn (n := K.val) fun i =>
      core.num.U64.from_le_bytes (window s.val i.val)))
  else fail .panic

end Libssz.EthTypesModel
