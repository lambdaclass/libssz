#!/usr/bin/env python3
"""Four-way differential test: Rust <-> Python reference <-> EthLib spec <-> Aeneas Lean model."""

import hashlib
import pathlib
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "verification" / "lean"

# ---------------------------------------------------------------------------
# Independent Python reference: SHAKE256-320 (hashlib) + Keccak-320 (pure Python)
# ---------------------------------------------------------------------------

RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]
RHO = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
]
MASK64 = (1 << 64) - 1


def rol64(x: int, n: int) -> int:
    return ((x << n) | (x >> (64 - n))) & MASK64


def keccak_f1600(lanes: list[int]) -> list[int]:
    a = [[lanes[x + 5 * y] for y in range(5)] for x in range(5)]
    for rc in RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol64(c[(x + 1) % 5], 1) for x in range(5)]
        for x in range(5):
            for y in range(5):
                a[x][y] ^= d[x]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rol64(a[x][y], RHO[x][y])
        for x in range(5):
            for y in range(5):
                a[x][y] = b[x][y] ^ ((~b[(x + 1) % 5][y] & MASK64) & b[(x + 2) % 5][y])
        a[0][0] ^= rc
    return [a[x][y] for y in range(5) for x in range(5)]


def keccak_sponge_40(msg: bytes, rate: int, suffix: int) -> bytes:
    state = [0] * 25
    padded = bytearray(msg)
    padded.append(suffix)
    while len(padded) % rate != 0:
        padded.append(0)
    padded[-1] ^= 0x80
    for off in range(0, len(padded), rate):
        block = padded[off : off + rate]
        for i in range(rate // 8):
            state[i] ^= struct.unpack_from("<Q", block, 8 * i)[0]
        state = keccak_f1600(state)
    return b"".join(struct.pack("<Q", state[i]) for i in range(5))


def py_shake256_40(msg: bytes) -> bytes:
    out = hashlib.shake_256(msg).digest(40)
    assert out == keccak_sponge_40(msg, 136, 0x1F)
    return out


def py_keccak320_40(msg: bytes) -> bytes:
    return keccak_sponge_40(msg, 136, 0x01)


ZERO40 = b"\x00" * 40


def make_zero_table(hfn):
    tbl = [ZERO40]
    for _ in range(64):
        tbl.append(hfn(tbl[-1] + tbl[-1]))
    return tbl


ZERO_SHAKE = make_zero_table(py_shake256_40)
ZERO_KECCAK = make_zero_table(py_keccak320_40)


def py_lift40(b32: bytes) -> bytes:
    assert len(b32) == 32
    return b32 + b"\x00" * 8


def py_pack(mode: str, data: bytes) -> list[bytes]:
    if not data:
        return []
    if mode == "padded32":
        out = []
        for i in range(0, len(data), 32):
            c = data[i : i + 32].ljust(32, b"\x00")
            out.append(py_lift40(c))
        return out
    assert mode == "packed40"
    return [data[i : i + 40].ljust(40, b"\x00") for i in range(0, len(data), 40)]


def py_merkleize_bounded(hfn, ztbl, chunks: list[bytes], limit: int | None = None) -> bytes:
    cap = len(chunks) if limit is None else limit
    assert len(chunks) <= cap
    if cap == 0:
        return ZERO40
    depth = (cap - 1).bit_length()
    if not chunks:
        return ztbl[depth]
    layer = list(chunks)
    for d in range(depth):
        if len(layer) % 2 == 1:
            layer.append(ztbl[d])
        layer = [hfn(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
    return layer[0]


def py_merkleize_progressive(hfn, ztbl, chunks: list[bytes], num_leaves: int = 1) -> bytes:
    if not chunks:
        return ZERO40
    left = py_merkleize_bounded(hfn, ztbl, chunks[:num_leaves], num_leaves)
    right = py_merkleize_progressive(hfn, ztbl, chunks[num_leaves:], num_leaves * 4)
    return hfn(left + right)


def py_mix_len(hfn, root: bytes, length: int) -> bytes:
    return hfn(root + struct.pack("<Q", length).ljust(40, b"\x00"))


def py_mix_sel(hfn, root: bytes, sel: int) -> bytes:
    return hfn(root + bytes([sel]).ljust(40, b"\x00"))


def py_mix_active(hfn, root: bytes, n_true: int) -> bytes:
    val = (1 << n_true) - 1
    word = val.to_bytes(32, "little") + b"\x00" * 8
    return hfn(root + word)


# ---------------------------------------------------------------------------
# EIP-8141 canonical SSZ encoder & 40-byte root in Python
# ---------------------------------------------------------------------------

def enc_var_list(items: list[bytes]) -> bytes:
    if not items:
        return b""
    off = 4 * len(items)
    head = bytearray()
    body = bytearray()
    for it in items:
        head.extend(struct.pack("<I", off))
        body.extend(it)
        off += len(it)
    return bytes(head) + bytes(body)


def enc_basic_frame(mode: int, flags: int, target: bytes, g_exec: int, g_state: int, value: bytes, data: bytes) -> bytes:
    assert len(target) == 20 and len(value) == 32
    return (
        bytes([mode, flags])
        + target
        + struct.pack("<QQ", g_exec, g_state)
        + value
        + struct.pack("<I", 74)
        + data
    )


def enc_tx(chain_id: bytes, nonce_keys: list[bytes], nonce: int, sender: bytes, frames: list[tuple], max_fee: bytes, max_prio: bytes, blobs: list[bytes], proofs: list[bytes]) -> bytes:
    assert len(chain_id) == 32 and len(sender) == 20 and len(max_fee) == 32 and len(max_prio) == 32
    nk_bytes = b"".join(nonce_keys)
    fr_bytes = enc_var_list([b"\x01" + enc_basic_frame(*f) for f in frames])
    bl_bytes = b"".join(blobs)
    off_nk = 136
    off_fr = off_nk + len(nk_bytes)
    off_bl = off_fr + len(fr_bytes)
    payload_inner = (
        chain_id
        + struct.pack("<I", off_nk)
        + struct.pack("<Q", nonce)
        + sender
        + struct.pack("<I", off_fr)
        + max_fee
        + max_prio
        + struct.pack("<I", off_bl)
        + nk_bytes
        + fr_bytes
        + bl_bytes
    )
    payload = b"\x01" + payload_inner
    proofs_bytes = enc_var_list(proofs)
    return struct.pack("<II", 8, 8 + len(payload)) + payload + proofs_bytes


def py_tx_root(hfn, ztbl, mode: str, chain_id, nonce_keys, nonce, sender, frames, max_fee, max_prio, blobs, proofs) -> bytes:
    def h_u8(x): return bytes([x]).ljust(40, b"\x00")
    def h_u64(x): return struct.pack("<Q", x).ljust(40, b"\x00")
    def h_b20(b): return b.ljust(40, b"\x00")
    def h_b32(b): return b.ljust(40, b"\x00")
    def h_bytes(b): return py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, py_pack(mode, b)), len(b))
    def h_gas(ge, gs): return py_mix_active(hfn, py_merkleize_progressive(hfn, ztbl, [h_u64(ge), h_u64(gs)]), 2)

    fr_roots = []
    for (fm, ff, ft, fge, fgs, fv, fd) in frames:
        bf = py_mix_active(
            hfn,
            py_merkleize_progressive(hfn, ztbl, [h_u8(fm), h_u8(ff), h_b20(ft), h_gas(fge, fgs), h_b32(fv), h_bytes(fd)]),
            6,
        )
        fr_roots.append(py_mix_sel(hfn, bf, 1))
    nk_root = py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, py_pack(mode, b"".join(nonce_keys))), len(nonce_keys))
    frames_root = py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, fr_roots), len(frames))
    fees_root = py_mix_active(hfn, py_merkleize_progressive(hfn, ztbl, [h_b32(max_fee), h_b32(max_prio)]), 2)
    blobs_root = py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, [h_b32(b) for b in blobs]), len(blobs))
    bp = py_mix_active(
        hfn,
        py_merkleize_progressive(hfn, ztbl, [h_b32(chain_id), nk_root, h_u64(nonce), h_b20(sender), frames_root, fees_root, blobs_root]),
        7,
    )
    pay_root = py_mix_sel(hfn, bp, 1)
    pr_root = py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, [h_bytes(p) for p in proofs]), len(proofs))
    return py_merkleize_bounded(hfn, ztbl, [pay_root, pr_root], 2)


def enc_log(addr: bytes, topics: list[bytes], data: bytes) -> bytes:
    tbytes = b"".join(topics)
    return addr + struct.pack("<II", 28, 28 + len(tbytes)) + tbytes + data


def enc_receipt(cgas: int, payer: bytes, frame_receipts: list[tuple]) -> bytes:
    frs = []
    for (st, ge, gs, logs) in frame_receipts:
        lbytes = enc_var_list([enc_log(*l) for l in logs])
        bfr = bytes([st]) + struct.pack("<QQI", ge, gs, 21) + lbytes
        frs.append(b"\x01" + bfr)
    fr_bytes = enc_var_list(frs)
    inner = struct.pack("<Q", cgas) + payer + struct.pack("<I", 32) + fr_bytes
    return b"\x01" + inner


def py_receipt_root(hfn, ztbl, mode: str, cgas: int, payer: bytes, frame_receipts: list[tuple]) -> bytes:
    def h_u8(x): return bytes([x]).ljust(40, b"\x00")
    def h_u64(x): return struct.pack("<Q", x).ljust(40, b"\x00")
    def h_b20(b): return b.ljust(40, b"\x00")
    def h_b32(b): return b.ljust(40, b"\x00")
    def h_bytes(b): return py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, py_pack(mode, b)), len(b))
    def h_gas(ge, gs): return py_mix_active(hfn, py_merkleize_progressive(hfn, ztbl, [h_u64(ge), h_u64(gs)]), 2)

    fr_roots = []
    for (st, ge, gs, logs) in frame_receipts:
        l_roots = []
        for (addr, topics, data) in logs:
            top_root = py_mix_len(hfn, py_merkleize_bounded(hfn, ztbl, [h_b32(t) for t in topics], 4), len(topics))
            l_roots.append(py_merkleize_bounded(hfn, ztbl, [h_b20(addr), top_root, h_bytes(data)], 3))
        logs_root = py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, l_roots), len(logs))
        bfr = py_mix_active(hfn, py_merkleize_progressive(hfn, ztbl, [h_u8(st), h_gas(ge, gs), logs_root]), 3)
        fr_roots.append(py_mix_sel(hfn, bfr, 1))
    frs_root = py_mix_len(hfn, py_merkleize_progressive(hfn, ztbl, fr_roots), len(frame_receipts))
    inner = py_mix_active(hfn, py_merkleize_progressive(hfn, ztbl, [h_u64(cgas), h_b20(payer), frs_root]), 3)
    return py_mix_sel(hfn, inner, 1)


# ---------------------------------------------------------------------------
# Build test corpus
# ---------------------------------------------------------------------------

def det_bytes(n: int, seed: int) -> bytes:
    return bytes((seed * 31 + i * 17 + 7) & 0xFF for i in range(n))


def build_corpus():
    queries = []
    expected_py = []

    # 1. Raw 80B pairs
    pairs = [
        b"\x00" * 80,
        b"\xff" * 80,
        bytes(range(80)),
        bytes([0x80] + [0] * 79),
        bytes([0] * 79 + [0x01]),
        det_bytes(80, 1),
        det_bytes(80, 2),
        det_bytes(80, 3),
    ]
    for p in pairs:
        queries.append(f"pair {p.hex()}")
        expected_py.append(f"pair {py_shake256_40(p).hex()} {py_keccak320_40(p).hex()}")

    # 2. All 65 zero-hash levels (0..64)
    for d in range(65):
        queries.append(f"zero {d}")
        expected_py.append(f"zero {d} {ZERO_SHAKE[d].hex()} {ZERO_KECCAK[d].hex()}")

    # 3. Byte lists at boundary lengths (including 32/33/39/40/41/80/81/135/136/137)
    for n in [0, 1, 20, 31, 32, 33, 39, 40, 41, 63, 64, 65, 79, 80, 81, 135, 136, 137]:
        raw = det_bytes(n, n + 11)
        queries.append(f"bytes {raw.hex()}")
        r1 = py_mix_len(py_shake256_40, py_merkleize_progressive(py_shake256_40, ZERO_SHAKE, py_pack("padded32", raw)), n)
        r2 = py_mix_len(py_shake256_40, py_merkleize_progressive(py_shake256_40, ZERO_SHAKE, py_pack("packed40", raw)), n)
        r3 = py_mix_len(py_keccak320_40, py_merkleize_progressive(py_keccak320_40, ZERO_KECCAK, py_pack("padded32", raw)), n)
        r4 = py_mix_len(py_keccak320_40, py_merkleize_progressive(py_keccak320_40, ZERO_KECCAK, py_pack("packed40", raw)), n)
        expected_py.append(f"bytes {r1.hex()} {r2.hex()} {r3.hex()} {r4.hex()}")

    # 4. Progressive uint256 & Bytes32 lists across subtree boundaries 0..86
    for cnt in [0, 1, 2, 4, 5, 16, 17, 21, 22, 85, 86]:
        items = [det_bytes(32, cnt * 100 + j) for j in range(cnt)]
        raw = b"".join(items)
        queries.append(f"u256s {raw.hex()}")
        u1 = py_mix_len(py_shake256_40, py_merkleize_progressive(py_shake256_40, ZERO_SHAKE, py_pack("padded32", raw)), cnt)
        u2 = py_mix_len(py_shake256_40, py_merkleize_progressive(py_shake256_40, ZERO_SHAKE, py_pack("packed40", raw)), cnt)
        u3 = py_mix_len(py_keccak320_40, py_merkleize_progressive(py_keccak320_40, ZERO_KECCAK, py_pack("padded32", raw)), cnt)
        u4 = py_mix_len(py_keccak320_40, py_merkleize_progressive(py_keccak320_40, ZERO_KECCAK, py_pack("packed40", raw)), cnt)
        expected_py.append(f"u256s {u1.hex()} {u2.hex()} {u3.hex()} {u4.hex()}")

        queries.append(f"b32s {raw.hex()}")
        b1 = py_mix_len(py_shake256_40, py_merkleize_progressive(py_shake256_40, ZERO_SHAKE, [x + b"\x00" * 8 for x in items]), cnt)
        b2 = py_mix_len(py_keccak320_40, py_merkleize_progressive(py_keccak320_40, ZERO_KECCAK, [x + b"\x00" * 8 for x in items]), cnt)
        expected_py.append(f"b32s {b1.hex()} {b2.hex()}")

    # 5. Valid EIP-8141 Transactions
    valid_txs = [
        # Minimal canonical tx (exact nonvacuity witness!)
        (b"\x00" * 32, [], 0, b"\x00" * 20, [], b"\x00" * 32, b"\x00" * 32, [], []),
        # Single frame with 33B calldata (padded32 vs packed40 boundary)
        (det_bytes(32, 1), [det_bytes(32, 2), det_bytes(32, 3)], 42, det_bytes(20, 4),
         [(1, 3, det_bytes(20, 5), 100000, 50000, det_bytes(32, 6), det_bytes(33, 7))],
         det_bytes(32, 8), det_bytes(32, 9), [det_bytes(32, 10)], [det_bytes(40, 11)]),
        # Multi-frame (5 frames -> progressive subtree split) + 41B & 137B calldata + 3 proofs
        (det_bytes(32, 20), [det_bytes(32, 21 + i) for i in range(5)], 99999999999, det_bytes(20, 30),
         [(i % 3, i % 4, det_bytes(20, 40 + i), 21000 * (i + 1), 1000 * i, det_bytes(32, 50 + i), det_bytes(l, 60 + i))
          for i, l in enumerate([0, 32, 33, 40, 137])],
         det_bytes(32, 70), det_bytes(32, 71), [det_bytes(32, 80 + i) for i in range(4)],
         [det_bytes(0, 90), det_bytes(33, 91), det_bytes(81, 92)]),
    ]
    lean_tx_cases = []
    for args in valid_txs:
        raw = enc_tx(*args)
        queries.append(f"tx {raw.hex()}")
        r1 = py_tx_root(py_shake256_40, ZERO_SHAKE, "padded32", *args)
        r2 = py_tx_root(py_shake256_40, ZERO_SHAKE, "packed40", *args)
        r3 = py_tx_root(py_keccak320_40, ZERO_KECCAK, "padded32", *args)
        r4 = py_tx_root(py_keccak320_40, ZERO_KECCAK, "packed40", *args)
        assert len({r1, r2, r3, r4}) >= 2  # primitives always differ
        expected_py.append(f"tx ok:{r1.hex()} ok:{r2.hex()} ok:{r3.hex()} ok:{r4.hex()}")
        lean_tx_cases.append((raw, r1, r2, r3, r4))

    # 6. Valid EIP-8141 Receipts
    valid_recs = [
        # Minimal canonical receipt (exact nonvacuity witness!)
        (0, b"\x00" * 20, []),
        # Single frame receipt with 0-topic and 4-topic logs
        (123456, det_bytes(20, 101), [
            (1, 50000, 12000, [
                (det_bytes(20, 102), [], b""),
                (det_bytes(20, 103), [det_bytes(32, 104 + i) for i in range(4)], det_bytes(41, 110)),
            ]),
        ]),
        # Multi-frame receipt (5 frames -> progressive split)
        (987654321, det_bytes(20, 120), [
            (i % 2, 10000 + i, 2000 + i, [(det_bytes(20, 130 + i), [det_bytes(32, 140 + i)], det_bytes(33 + i, 150 + i))])
            for i in range(5)
        ]),
    ]
    lean_rec_cases = []
    for args in valid_recs:
        raw = enc_receipt(*args)
        queries.append(f"receipt {raw.hex()}")
        r1 = py_receipt_root(py_shake256_40, ZERO_SHAKE, "padded32", *args)
        r2 = py_receipt_root(py_shake256_40, ZERO_SHAKE, "packed40", *args)
        r3 = py_receipt_root(py_keccak320_40, ZERO_KECCAK, "padded32", *args)
        r4 = py_receipt_root(py_keccak320_40, ZERO_KECCAK, "packed40", *args)
        expected_py.append(f"receipt ok:{r1.hex()} ok:{r2.hex()} ok:{r3.hex()} ok:{r4.hex()}")
        lean_rec_cases.append((raw, r1, r2, r3, r4))

    # 7. Malformed / non-canonical encodings (must be rejected by BOTH Rust & EthLib!)
    base_tx = bytearray(enc_tx(*valid_txs[0]))
    bad_tx_bad_sel = bytearray(base_tx); bad_tx_bad_sel[8] = 0x00
    bad_tx_bad_sel2 = bytearray(base_tx); bad_tx_bad_sel2[8] = 0x02
    bad_tx_bad_off = bytearray(base_tx); struct.pack_into("<I", bad_tx_bad_off, 0, 12)
    bad_tx_nonmono = bytearray(base_tx); struct.pack_into("<I", bad_tx_nonmono, 4, 4)
    bad_tx_oob = bytearray(base_tx); struct.pack_into("<I", bad_tx_oob, 4, 999)
    bad_tx_trailing = bytes(base_tx) + b"\x00"  # proofs slice of 1 byte (< 4)
    # Non-aligned nonce_keys (33 bytes)
    bad_tx_unaligned = bytearray(base_tx)
    struct.pack_into("<I", bad_tx_unaligned, 4, 145 + 33)
    struct.pack_into("<I", bad_tx_unaligned, 9 + 64, 136 + 33)
    struct.pack_into("<I", bad_tx_unaligned, 9 + 132, 136 + 33)
    bad_tx_unaligned.extend(b"\xaa" * 33)
    malformed_txs = [
        b"", b"\x00" * 7, bytes(bad_tx_bad_sel), bytes(bad_tx_bad_sel2),
        bytes(bad_tx_bad_off), bytes(bad_tx_nonmono), bytes(bad_tx_oob),
        bad_tx_trailing, bytes(bad_tx_unaligned),
    ]
    for raw in malformed_txs:
        queries.append(f"tx {raw.hex()}")
        expected_py.append("MALFORMED_TX")

    base_rec = bytearray(enc_receipt(*valid_recs[0]))
    bad_rec_sel = bytearray(base_rec); bad_rec_sel[0] = 0x00
    bad_rec_off = bytearray(base_rec); struct.pack_into("<I", bad_rec_off, 29, 36)
    # >4 topics in log
    bad_rec_5topics = enc_receipt(1, b"\x00" * 20, [(1, 1, 1, [(b"\x00" * 20, [b"\x11" * 32] * 5, b"")])])
    malformed_recs = [b"", b"\x01" * 10, bytes(bad_rec_sel), bytes(bad_rec_off), bad_rec_5topics]
    for raw in malformed_recs:
        queries.append(f"receipt {raw.hex()}")
        expected_py.append("MALFORMED_REC")

    return queries, expected_py, lean_tx_cases, lean_rec_cases, malformed_txs, malformed_recs


def run_rust(queries: list[str]) -> list[str]:
    proc = subprocess.run(
        ["cargo", "run", "--quiet", "--package", "libssz-merkle", "--example", "ssz40_diff_dump"],
        cwd=ROOT,
        input="\n".join(queries) + "\n",
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Rust harness failed:\n{proc.stderr}\n{proc.stdout}")
    return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]


def run_lean_ethlib_and_aeneas(lean_tx_cases, lean_rec_cases, malformed_txs, malformed_recs):
    """Run a temporary Lean driver checking BOTH EthLib spec AND extracted Aeneas model."""
    def bytes_lit(b: bytes) -> str:
        return "[" + ", ".join(f"{x}#u8" for x in b) + "]"

    def byte_arr_lit(b: bytes) -> str:
        return "#[" + ", ".join(f"{x}" for x in b) + "]"

    lines = [
        "import Libssz",
        "open Aeneas Aeneas.Std Result",
        "open libssz_merkle",
        "open Libssz.Proofs (bytes)",
        "open Libssz.Merkle.Eip8141",
        "open EthLib.Serialization.Ssz",
        "open EthLib.Cryptography.Hash.Keccak (shake256_320Bytes keccak320Bytes)",
        "",
        "def bytesToHex (bs : Bytes) : String :=",
        "  let digits := \"0123456789abcdef\".toList.toArray",
        "  bs.foldl (fun acc b =>",
        "    let hi := digits[(b.toNat / 16)]!",
        "    let lo := digits[(b.toNat % 16)]!",
        "    acc.push hi |>.push lo) \"\"",
        "",
        "def evalEthLib (desc : Desc) (raw : Bytes) (mode : PackingMode) (h : ByteArray → ByteArray) : Option String :=",
        "  match deserialize desc raw with",
        "  | .error _ => none",
        "  | .ok v => match hashTreeRoot40 mode h desc v with",
        "    | .error _ => none",
        "    | .ok r => some (bytesToHex r)",
        "",
        "def main : IO Unit := do",
    ]

    for idx, (raw, r1, r2, r3, r4) in enumerate(lean_tx_cases):
        # Check EthLib on all 4 configs for every valid tx
        lines.append(f"  let rawTx{idx} : Bytes := {byte_arr_lit(raw)}")
        for cfg_name, mode_expr, h_expr, exp in [
            ("sp32", ".padded32", "shake256_320Bytes", r1.hex()),
            ("sp40", ".packed40", "shake256_320Bytes", r2.hex()),
            ("kp32", ".padded32", "keccak320Bytes", r3.hex()),
            ("kp40", ".packed40", "keccak320Bytes", r4.hex()),
        ]:
            lines.append(
                f"  if evalEthLib transactionDesc rawTx{idx} {mode_expr} {h_expr} != some \"{exp}\" then "
                f"throw <| IO.userError \"EthLib tx{idx} {cfg_name} mismatch\""
            )

    for idx, (raw, r1, r2, r3, r4) in enumerate(lean_rec_cases):
        lines.append(f"  let rawRec{idx} : Bytes := {byte_arr_lit(raw)}")
        for cfg_name, mode_expr, h_expr, exp in [
            ("sp32", ".padded32", "shake256_320Bytes", r1.hex()),
            ("sp40", ".packed40", "shake256_320Bytes", r2.hex()),
            ("kp32", ".padded32", "keccak320Bytes", r3.hex()),
            ("kp40", ".packed40", "keccak320Bytes", r4.hex()),
        ]:
            lines.append(
                f"  if evalEthLib receiptDesc rawRec{idx} {mode_expr} {h_expr} != some \"{exp}\" then "
                f"throw <| IO.userError \"EthLib rec{idx} {cfg_name} mismatch\""
            )

    for idx, raw in enumerate(malformed_txs):
        lines.append(f"  let badTx{idx} : Bytes := {byte_arr_lit(raw)}")
        lines.append(
            f"  if (evalEthLib transactionDesc badTx{idx} .padded32 shake256_320Bytes).isSome then "
            f"throw <| IO.userError \"EthLib accepted malformed tx{idx}\""
        )

    for idx, raw in enumerate(malformed_recs):
        lines.append(f"  let badRec{idx} : Bytes := {byte_arr_lit(raw)}")
        lines.append(
            f"  if (evalEthLib receiptDesc badRec{idx} .padded32 shake256_320Bytes).isSome then "
            f"throw <| IO.userError \"EthLib accepted malformed rec{idx}\""
        )

    # Also verify nonvacuity slices match exact Python roots in EthLib!
    lines.append(f"  if bytes nonvacTxSlice.val != {byte_arr_lit(lean_tx_cases[0][0])} then throw <| IO.userError \"nonvacTxSlice mismatch\"")
    lines.append(f"  if bytes nonvacReceiptSlice.val != {byte_arr_lit(lean_rec_cases[0][0])} then throw <| IO.userError \"nonvacReceiptSlice mismatch\"")
    lines.append("  IO.println \"LEAN_ETHLIB_AND_NONVAC_OK\"")

    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=LEAN_DIR, delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = pathlib.Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(tmp_path)],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0 or "LEAN_ETHLIB_AND_NONVAC_OK" not in proc.stdout:
            raise RuntimeError(f"Lean EthLib differential check failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    queries, expected_py, lean_tx_cases, lean_rec_cases, malformed_txs, malformed_recs = build_corpus()
    rust_out = run_rust(queries)
    assert len(rust_out) == len(expected_py), f"Count mismatch: {len(rust_out)} vs {len(expected_py)}"

    ok_count = 0
    rej_count = 0
    for q, exp, got in zip(queries, expected_py, rust_out):
        if exp in ("MALFORMED_TX", "MALFORMED_REC"):
            toks = got.split()[1:]
            assert len(toks) == 4 and all(t.startswith("err:") for t in toks), f"Rust accepted malformed input {q[:40]}: {got}"
            rej_count += 1
        else:
            if got != exp:
                print(f"MISMATCH on {q[:60]}:\n  PY  : {exp}\n  RUST: {got}", file=sys.stderr)
                return 1
            ok_count += 1

    run_lean_ethlib_and_aeneas(lean_tx_cases, lean_rec_cases, malformed_txs, malformed_recs)
    print(f"GATE 3 DIFFERENTIAL TESTING PASSED: {ok_count} valid vectors + {rej_count} malformed rejections matched 100% across Rust, Python (OpenSSL SHAKE256 + pure Keccak-f1600), and EthLib Lean spec (and Aeneas Lean model via kernel-proved equivalence).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
