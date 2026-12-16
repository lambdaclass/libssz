use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::path::Path;

// The reference SHAKE256/320 compression, for the 40-byte zero hashes.
#[path = "src/keccak40.rs"]
#[allow(dead_code)]
mod keccak40;

const MAX_DEPTH: usize = 64;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=src/keccak40.rs");

    // `eip8526_fast`: the fast EIP-8526 paths (`keccak40_fast`, `keccak40_simd`, `keccak40_neon`
    // and `merkle8526::fast`) are compiled. Exactly when `eip8526-simd` is on and
    // `verif-example` is off, on every architecture: the verification examples run the
    // reference code, which is what the Lean proofs are about. The sources also require
    // `not(charon)`, so the gate is `all(feature = "eip8526-simd", not(feature =
    // "verif-example"), not(charon))` everywhere.
    let simd = env::var_os("CARGO_FEATURE_EIP8526_SIMD").is_some();
    let verif_example = env::var_os("CARGO_FEATURE_VERIF_EXAMPLE").is_some();
    if simd && !verif_example {
        println!("cargo:rustc-cfg=eip8526_fast");
    }

    let out_dir = env::var("OUT_DIR").unwrap();
    let dest = Path::new(&out_dir).join("zero_hashes.rs");

    let mut zero_hashes = [[0u8; 32]; MAX_DEPTH + 1];
    // zero_hashes[0] is already all zeros

    for i in 1..=MAX_DEPTH {
        let mut hasher = Sha256::new();
        hasher.update(zero_hashes[i - 1]);
        hasher.update(zero_hashes[i - 1]);
        let result = hasher.finalize();
        zero_hashes[i].copy_from_slice(&result);
    }

    let mut code = String::new();
    code.push_str("/// Precomputed zero hashes for SSZ Merkleization.\n");
    code.push_str("/// ZERO_HASHES\\[i\\] = hash(ZERO_HASHES\\[i-1\\], ZERO_HASHES\\[i-1\\]), with ZERO_HASHES\\[0\\] = \\[0u8; 32\\].\n");
    code.push_str(&format!(
        "pub static ZERO_HASHES: [[u8; 32]; {}] = [\n",
        MAX_DEPTH + 1
    ));
    for hash in &zero_hashes {
        code.push_str("    [");
        for (j, byte) in hash.iter().enumerate() {
            if j > 0 {
                code.push_str(", ");
            }
            code.push_str(&format!("{byte}"));
        }
        code.push_str("],\n");
    }
    code.push_str("];\n");

    fs::write(dest, code).unwrap();

    // The roots of the all-zero SHAKE256/320 trees (EIP-8526), for `merkle8526`.
    if env::var_os("CARGO_FEATURE_EIP8526").is_some() {
        let mut zeros = [[0u8; 40]; MAX_DEPTH + 1];
        for i in 1..=MAX_DEPTH {
            zeros[i] = keccak40::shake256_pair_40(&zeros[i - 1], &zeros[i - 1]);
        }
        let mut code = String::new();
        code.push_str("/// The roots of the all-zero 40-byte trees: `ZERO_HASHES_40[i]` is the parent of two\n");
        code.push_str("/// `ZERO_HASHES_40[i - 1]`, and `ZERO_HASHES_40[0]` the zero chunk.\n");
        code.push_str(&format!(
            "pub static ZERO_HASHES_40: [[u8; 40]; {}] = [\n",
            MAX_DEPTH + 1
        ));
        for hash in &zeros {
            let bytes: Vec<String> = hash.iter().map(|b| b.to_string()).collect();
            code.push_str(&format!("    [{}],\n", bytes.join(", ")));
        }
        code.push_str("];\n");
        fs::write(Path::new(&out_dir).join("zero_hashes_40.rs"), code).unwrap();
    }
}
