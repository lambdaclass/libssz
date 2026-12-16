//! EIP-8526 SHAKE256/320 Merkleization, against SHA-256 on the same inputs.
//!
//! ```text
//! cargo bench -p ssz-bench --features eip8526-simd --bench eip8526
//! ```
//!
//! Without `eip8526-simd` the same groups run the reference code.

use criterion::{black_box, criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use libssz_merkle::merkle8526::{
    compute_merkle_proof_40, list_root_40, merkleize_40, merkleize_bytes_40,
    merkleize_bytes_progressive_40, merkleize_in_place_40, mix_in_length_40, pack_bytes_40,
    progressive_list_root_40, shake256_pair_40, verify_merkle_proof_40, Node40, Shake256_320Hasher,
};
use libssz_merkle::{merkleize, merkleize_progressive, mix_in_length, pack, Node, Sha2Hasher};

fn bytes(len: usize) -> Vec<u8> {
    let mut state = 0x8526u64;
    (0..len)
        .map(|_| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as u8
        })
        .collect()
}

fn nodes40(count: usize) -> Vec<Node40> {
    bytes(count * 40).as_chunks::<40>().0.to_vec()
}

fn nodes32(count: usize) -> Vec<Node> {
    bytes(count * 32).as_chunks::<32>().0.to_vec()
}

fn pair(c: &mut Criterion) {
    let mut group = c.benchmark_group("eip8526/pair");
    let l = [1u8; 40];
    let r = [2u8; 40];
    group.bench_function("shake256_320_reference", |b| {
        b.iter(|| shake256_pair_40(black_box(&l), black_box(&r)))
    });
    group.bench_function("shake256_320", |b| {
        b.iter(|| Shake256_320Hasher.hash_pair(black_box(&l), black_box(&r)))
    });
    let l32 = [1u8; 32];
    let r32 = [2u8; 32];
    group.bench_function("sha256", |b| {
        b.iter(|| libssz_merkle::hash_nodes(&Sha2Hasher, black_box(&l32), black_box(&r32)))
    });
    group.finish();
}

fn chunks(c: &mut Criterion) {
    let mut group = c.benchmark_group("eip8526/merkleize_chunks");
    for count in [16usize, 256, 4096, 65536] {
        group.throughput(Throughput::Elements(count as u64));
        let n40 = nodes40(count);
        let n32 = nodes32(count);
        group.bench_with_input(BenchmarkId::new("shake256_320", count), &n40, |b, n| {
            b.iter(|| merkleize_40(black_box(n), None).unwrap())
        });
        group.bench_with_input(
            BenchmarkId::new("shake256_320_in_place", count),
            &n40,
            |b, n| {
                b.iter_batched_ref(
                    || n.clone(),
                    |n| merkleize_in_place_40(n, None).unwrap(),
                    criterion::BatchSize::LargeInput,
                )
            },
        );
        group.bench_with_input(BenchmarkId::new("sha256", count), &n32, |b, n| {
            b.iter(|| merkleize(&Sha2Hasher, black_box(n), None))
        });
    }
    group.finish();
}

fn byte_roots(c: &mut Criterion) {
    let mut group = c.benchmark_group("eip8526/bytes");
    for len in [1024usize, 128 * 1024, 1024 * 1024] {
        group.throughput(Throughput::Bytes(len as u64));
        let data = bytes(len);
        group.bench_with_input(
            BenchmarkId::new("shake256_320_bounded", len),
            &data,
            |b, d| {
                b.iter(|| {
                    let root = merkleize_bytes_40(black_box(d), Some(1 << 20)).unwrap();
                    mix_in_length_40(&root, d.len())
                })
            },
        );
        group.bench_with_input(
            BenchmarkId::new("shake256_320_progressive", len),
            &data,
            |b, d| {
                b.iter(|| {
                    let root = merkleize_bytes_progressive_40(black_box(d)).unwrap();
                    mix_in_length_40(&root, d.len())
                })
            },
        );
        group.bench_with_input(
            BenchmarkId::new("shake256_320_pack_then_merkleize", len),
            &data,
            |b, d| {
                b.iter(|| {
                    merkleize_40(&pack_bytes_40(black_box(d)).unwrap(), Some(1 << 20)).unwrap()
                })
            },
        );
        group.bench_with_input(BenchmarkId::new("sha256_bounded", len), &data, |b, d| {
            b.iter(|| {
                let root = merkleize(&Sha2Hasher, &pack(black_box(d)), Some(1 << 20));
                mix_in_length(&Sha2Hasher, &root, d.len())
            })
        });
        group.bench_with_input(
            BenchmarkId::new("sha256_progressive", len),
            &data,
            |b, d| {
                b.iter(|| {
                    let root = merkleize_progressive(&Sha2Hasher, &pack(black_box(d)));
                    mix_in_length(&Sha2Hasher, &root, d.len())
                })
            },
        );
    }
    group.finish();
}

fn basic_lists(c: &mut Criterion) {
    let mut group = c.benchmark_group("eip8526/basic_lists");
    for count in [100usize, 10_000] {
        let longs: Vec<u64> = (0..count as u64).collect();
        let wide: Vec<u128> = (0..count as u128).collect();
        group.throughput(Throughput::Elements(count as u64));
        group.bench_with_input(BenchmarkId::new("uint64_list", count), &longs, |b, v| {
            b.iter(|| list_root_40(black_box(v), 1 << 20).unwrap())
        });
        group.bench_with_input(
            BenchmarkId::new("uint64_progressive", count),
            &longs,
            |b, v| b.iter(|| progressive_list_root_40(black_box(v)).unwrap()),
        );
        group.bench_with_input(BenchmarkId::new("uint128_list", count), &wide, |b, v| {
            b.iter(|| list_root_40(black_box(v), 1 << 20).unwrap())
        });
    }
    group.finish();
}

fn proofs(c: &mut Criterion) {
    let mut group = c.benchmark_group("eip8526/proof");
    let chunks = nodes40(4096);
    let index = (1u64 << 12) + 1234;
    let root = merkleize_40(&chunks, None).unwrap();
    let branch = compute_merkle_proof_40(&chunks, None, index).unwrap();
    group.bench_function("verify_depth_12", |b| {
        b.iter(|| verify_merkle_proof_40(black_box(&chunks[1234]), &branch, index, &root).unwrap())
    });
    group.bench_function("compute_depth_12", |b| {
        b.iter(|| compute_merkle_proof_40(black_box(&chunks), None, index).unwrap())
    });
    group.finish();
}

criterion_group!(benches, pair, chunks, byte_roots, basic_lists, proofs);
criterion_main!(benches);
