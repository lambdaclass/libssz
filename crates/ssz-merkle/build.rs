use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::path::Path;

#[path = "src/keccak40.rs"]
#[allow(dead_code)]
mod keccak40;

const MAX_DEPTH: usize = 64;

fn format_table_40(doc: &str, cfg: &str, name: &str, hashes: &[[u8; 40]; MAX_DEPTH + 1]) -> String {
    let mut code = String::new();
    code.push_str(doc);
    code.push_str(cfg);
    code.push_str(&format!(
        "pub static {name}: [[u8; 40]; {}] = [\n",
        MAX_DEPTH + 1
    ));
    for hash in hashes {
        code.push_str("    [");
        for (j, byte) in hash.iter().enumerate() {
            if j > 0 {
                code.push_str(", ");
            }
            code.push_str(&format!("{byte}"));
        }
        code.push_str("],\n");
    }
    code.push_str("];\n\n");
    code
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=src/keccak40.rs");

    let out_dir = env::var("OUT_DIR").unwrap();

    // 32-byte SHA-256 zero hashes (unchanged)
    let dest = Path::new(&out_dir).join("zero_hashes.rs");
    let mut zero_hashes = [[0u8; 32]; MAX_DEPTH + 1];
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

    // 40-byte SHAKE256-320 and Keccak-320 zero hashes
    let mut zh_shake = [[0u8; 40]; MAX_DEPTH + 1];
    let mut zh_keccak = [[0u8; 40]; MAX_DEPTH + 1];
    for i in 1..=MAX_DEPTH {
        zh_shake[i] = keccak40::shake256_pair_40(&zh_shake[i - 1], &zh_shake[i - 1]);
        zh_keccak[i] = keccak40::keccak_pair_40(&zh_keccak[i - 1], &zh_keccak[i - 1]);
    }

    let mut code40 = String::new();
    code40.push_str(&format_table_40(
        "/// Precomputed zero hashes for 40-byte SHAKE256-320 SSZ Merkleization.\n",
        "#[cfg(feature = \"shake256-40\")]\n",
        "ZERO_HASHES_SHAKE256_40",
        &zh_shake,
    ));
    code40.push_str(&format_table_40(
        "/// Precomputed zero hashes for 40-byte Keccak-320 SSZ Merkleization.\n",
        "#[cfg(feature = \"keccak-40\")]\n",
        "ZERO_HASHES_KECCAK_40",
        &zh_keccak,
    ));
    let dest40 = Path::new(&out_dir).join("zero_hashes_40.rs");
    fs::write(dest40, code40).unwrap();
}
