import Lake
open Lake DSL

-- Aeneas' Lean library: the model of Rust (`Result`, `U64`, `Slice`, `Vec`, the `step` tactics).
-- Pinned to the Aeneas commit that generated the model in `Libssz/**/Code/`.
require aeneas from git "https://github.com/AeneasVerif/aeneas.git" @
  "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"

-- The specification: EthLib's SSZ serialization and Merkleization.
require EthLib from git "https://github.com/ethereum/EthLib.git" @
  "ae3feef8c7356882a6cc3bf28d9d81e06381aca1"

package «libssz-verification» where
  leanOptions := #[⟨`maxHeartbeats, (1000000 : Nat)⟩]

@[default_target]
lean_lib «Libssz» where
  roots := #[`Libssz]
  requiresModuleSystem := true

/-- Runs the Lean model of libssz and EthLib's specification on given inputs; used by the
differential test in `../difftest`. -/
lean_exe «difftest» where
  root := `DiffTest

/-- The models of the x86 intrinsics and the Aeneas model of the SHA-NI kernel of
`ssz-merkle`; used by `../difftest-merkle`. -/
lean_exe «difftest-merkle» where
  root := `DiffTestMerkle

/-- The models of the AArch64 intrinsics and the Aeneas model of the `neon.rs` kernel; used by
`../scripts/gen_neon_vectors.py`, which stores their answers for the test in
`../difftest-merkle/tests/neon.rs` (which runs on an ARM machine). -/
lean_exe «difftest-merkle-neon» where
  root := `DiffTestMerkleNeon
