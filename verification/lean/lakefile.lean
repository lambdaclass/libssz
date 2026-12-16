import Lake
open Lake DSL

-- Aeneas' Lean library: the model of Rust (`Result`, `U64`, `Slice`, `Vec`, the `step` tactics).
-- Pinned to the Aeneas commit that generated the model in `Libssz/**/Code/`.
require aeneas from git "https://github.com/AeneasVerif/aeneas.git" @
  "b89ab1eb38812ae8d668fae9974bbb92ca3eb37f" / "backends/lean"

-- The specification: EthLib's SSZ serialization and Merkleization, and its EIP-8526
-- SHAKE256/320 Merkleization (`EthLib.Serialization.Ssz.Eip8526`, ethereum/EthLib#6435).
require EthLib from git "https://github.com/lambdaclass/EthLib.git" @
  "31cc00bf60df96ac400d489ee833703d2e5fa30e"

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

/-- The Aeneas model of the EIP-8526 SHAKE256/320 code of `ssz-merkle` and EthLib's EIP-8526
specification; used by the differential test in `../difftest-8526`. -/
lean_exe «difftest-8526» where
  root := `DiffTest8526
