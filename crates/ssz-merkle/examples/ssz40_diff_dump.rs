use std::io::{self, BufRead};

use libssz_merkle::eip8141::{
    checked_receipt_root_keccak320_packed40, checked_receipt_root_keccak320_padded32,
    checked_receipt_root_shake256_packed40, checked_receipt_root_shake256_padded32,
    checked_tx_root_keccak320_packed40, checked_tx_root_keccak320_padded32,
    checked_tx_root_shake256_packed40, checked_tx_root_shake256_padded32,
};
use libssz_merkle::keccak40::{keccak_pair_40, shake256_pair_40};
use libssz_merkle::merkle40::{
    progressive_byte_list_root_40, progressive_bytes32_list_root_40,
    progressive_uint256_list_root_40, Keccak40Hasher, MerkleHasher40, PackingMode40,
    Shake256Hasher40, Uint256,
};

fn decode_hex(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    assert!(b.len() % 2 == 0);
    let mut out = Vec::with_capacity(b.len() / 2);
    let mut i = 0;
    while i < b.len() {
        let hi = (b[i] as char).to_digit(16).unwrap() as u8;
        let lo = (b[i + 1] as char).to_digit(16).unwrap() as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn fmt_res(r: Result<[u8; 40], libssz_merkle::merkle40::Merkle40Error>) -> String {
    match r {
        Ok(n) => format!("ok:{}", encode_hex(&n)),
        Err(e) => format!("err:{:?}", e),
    }
}

fn main() {
    let stdin = io::stdin();
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.splitn(2, ' ');
        let kind = parts.next().unwrap();
        let arg = parts.next().unwrap_or("");
        match kind {
            "pair" => {
                let raw = decode_hex(arg);
                assert_eq!(raw.len(), 80);
                let mut l = [0u8; 40];
                let mut r = [0u8; 40];
                l.copy_from_slice(&raw[..40]);
                r.copy_from_slice(&raw[40..]);
                let s = shake256_pair_40(&l, &r);
                let k = keccak_pair_40(&l, &r);
                println!("pair {} {}", encode_hex(&s), encode_hex(&k));
            }
            "zero" => {
                let depth: usize = arg.parse().unwrap();
                let s = Shake256Hasher40.zero_hash_40(depth);
                let k = Keccak40Hasher.zero_hash_40(depth);
                println!("zero {} {} {}", depth, encode_hex(&s), encode_hex(&k));
            }
            "bytes" => {
                let raw = decode_hex(arg);
                let r1 =
                    progressive_byte_list_root_40(&Shake256Hasher40, PackingMode40::Padded32, &raw);
                let r2 =
                    progressive_byte_list_root_40(&Shake256Hasher40, PackingMode40::Packed40, &raw);
                let r3 =
                    progressive_byte_list_root_40(&Keccak40Hasher, PackingMode40::Padded32, &raw);
                let r4 =
                    progressive_byte_list_root_40(&Keccak40Hasher, PackingMode40::Packed40, &raw);
                println!(
                    "bytes {} {} {} {}",
                    encode_hex(&r1),
                    encode_hex(&r2),
                    encode_hex(&r3),
                    encode_hex(&r4)
                );
            }
            "u256s" => {
                let raw = decode_hex(arg);
                assert!(raw.len() % 32 == 0);
                let mut items = Vec::with_capacity(raw.len() / 32);
                for chunk in raw.chunks_exact(32) {
                    let mut a = [0u8; 32];
                    a.copy_from_slice(chunk);
                    items.push(Uint256(a));
                }
                let r1 = progressive_uint256_list_root_40(
                    &Shake256Hasher40,
                    PackingMode40::Padded32,
                    &items,
                );
                let r2 = progressive_uint256_list_root_40(
                    &Shake256Hasher40,
                    PackingMode40::Packed40,
                    &items,
                );
                let r3 = progressive_uint256_list_root_40(
                    &Keccak40Hasher,
                    PackingMode40::Padded32,
                    &items,
                );
                let r4 = progressive_uint256_list_root_40(
                    &Keccak40Hasher,
                    PackingMode40::Packed40,
                    &items,
                );
                println!(
                    "u256s {} {} {} {}",
                    encode_hex(&r1),
                    encode_hex(&r2),
                    encode_hex(&r3),
                    encode_hex(&r4)
                );
            }
            "b32s" => {
                let raw = decode_hex(arg);
                assert!(raw.len() % 32 == 0);
                let mut items = Vec::with_capacity(raw.len() / 32);
                for chunk in raw.chunks_exact(32) {
                    let mut a = [0u8; 32];
                    a.copy_from_slice(chunk);
                    items.push(a);
                }
                let r1 = progressive_bytes32_list_root_40(&Shake256Hasher40, &items);
                let r2 = progressive_bytes32_list_root_40(&Keccak40Hasher, &items);
                println!("b32s {} {}", encode_hex(&r1), encode_hex(&r2));
            }
            "tx" => {
                let raw = decode_hex(arg);
                let r1 = checked_tx_root_shake256_padded32(&raw);
                let r2 = checked_tx_root_shake256_packed40(&raw);
                let r3 = checked_tx_root_keccak320_padded32(&raw);
                let r4 = checked_tx_root_keccak320_packed40(&raw);
                println!(
                    "tx {} {} {} {}",
                    fmt_res(r1),
                    fmt_res(r2),
                    fmt_res(r3),
                    fmt_res(r4)
                );
            }
            "receipt" => {
                let raw = decode_hex(arg);
                let r1 = checked_receipt_root_shake256_padded32(&raw);
                let r2 = checked_receipt_root_shake256_packed40(&raw);
                let r3 = checked_receipt_root_keccak320_padded32(&raw);
                let r4 = checked_receipt_root_keccak320_packed40(&raw);
                println!(
                    "receipt {} {} {} {}",
                    fmt_res(r1),
                    fmt_res(r2),
                    fmt_res(r3),
                    fmt_res(r4)
                );
            }
            other => panic!("unknown kind: {other}"),
        }
    }
}
