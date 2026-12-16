module
public import Libssz.Eip8526.Code.Funs
public import Libssz.Proofs.Bytes
public import EthLib.Serialization.Proofs.Ssz.Eip8526
@[expose] public section

/-!
# EIP-8526: Rust nodes as EthLib bytes

The translations shared by the EIP-8526 proofs. A node (`[u8; 40]`) is the EthLib `Bytes` of its
40 bytes (`bytes`, as everywhere in the proofs), and a slice of nodes the array of their `Bytes`,
which is what EthLib's 40-byte Merkle trees take.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-- A 40-byte node of the Rust code. -/
abbrev Node := Array Std.U8 40#usize

/-- The nodes of a slice as the array of `Bytes` that EthLib takes. -/
def chunksOf (l : List Node) : Array Bytes := (l.map fun n => bytes n.val).toArray

@[simp] theorem chunksOf_size (l : List Node) : (chunksOf l).size = l.length := by
  simp [chunksOf]

theorem chunksOf_getElem? (l : List Node) (k : Nat) :
    (chunksOf l)[k]? = l[k]?.map fun n => bytes n.val := by
  simp [chunksOf]

/-- A node has 40 bytes. -/
@[simp] theorem bytes_node_size (n : Node) : (bytes n.val).size = 40 := by
  simp

/-- A Rust result agrees with EthLib's: the same node, or an error on both sides. -/
def Agrees40 (r : core.result.Result Node merkle8526.Merkle40Error) (s : Except Err Bytes) :
    Prop :=
  match r with
  | .Ok n => s = .ok (bytes n.val)
  | .Err _ => ∃ e, s = .error e

end Libssz.Eip8526
