//! EIP-8141 Frame Transaction and Receipt SSZ types, canonical decoders, and 40-byte Merkleization.
//!
//! Implements the SSZ container, progressive container, progressive list, and compatible union
//! layouts specified by EIP-8141 (using EIP-7495, EIP-7916, and EIP-8016) with checked canonical
//! decoding and 40-byte Merkle roots over both hash primitives (`SHAKE256-320`, `Keccak-320`) and
//! both leaf-packing modes (`Padded32`, `Packed40`).

// The decoders test divisibility with `%`, not `is_multiple_of`: the Lean proofs
// (`Eip8141Decode.lean`) are about the `%` form, as Aeneas extracts it.
#![allow(clippy::manual_is_multiple_of)]

extern crate alloc;

use alloc::vec::Vec;

#[cfg(feature = "keccak-40")]
use crate::merkle40::Keccak40Hasher;
#[cfg(feature = "shake256-40")]
use crate::merkle40::Shake256Hasher40;
use crate::merkle40::{
    bounded_bytes32_list_root_40, lift_chunk_32_to_40, merkleize_40, merkleize_progressive_40,
    mix_in_active_fields_40, mix_in_length_40, mix_in_selector_40, progressive_byte_list_root_40,
    progressive_bytes32_list_root_40, progressive_uint256_list_root_40, HashTreeRoot40,
    Merkle40Error, MerkleHasher40, Node40, PackingMode40, Uint256,
};

/// SSZ 32-bit offset space bound (`2^32`).
const MAX_SSZ_BYTES: u64 = 0x1_0000_0000;

/// EIP-8141 `MAX_TOPICS_PER_LOG`.
pub const MAX_TOPICS_PER_LOG: usize = 4;

/// Selector for the single currently defined union option (`0x01`).
pub const UNION_SELECTOR_BASIC: u8 = 0x01;

/// Execution address (`ByteVector[20]`).
pub type ExecutionAddress = [u8; 20];

/// 32-byte hash / versioned hash (`ByteVector[32]`).
pub type Bytes32 = [u8; 32];

/// `FrameGasAmounts(ProgressiveContainer(active_fields=[1, 1]))`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FrameGasAmounts {
    pub execution: u64,
    pub state: u64,
}

/// `BasicFrame(ProgressiveContainer(active_fields=[1; 6]))`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BasicFrame {
    pub mode: u8,
    pub flags: u8,
    pub target: ExecutionAddress,
    pub limits: FrameGasAmounts,
    pub value: Uint256,
    pub data: Vec<u8>,
}

/// `Frame(CompatibleUnion({0x01: BasicFrame}))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Frame {
    Basic(BasicFrame),
}

/// `FrameTxFees(ProgressiveContainer(active_fields=[1, 1]))`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FrameTxFees {
    pub max_fee: Uint256,
    pub max_priority_fee_per_gas: Uint256,
}

/// `BasicFrameTransactionPayload(ProgressiveContainer(active_fields=[1; 7]))`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BasicFrameTransactionPayload {
    pub chain_id: Uint256,
    pub nonce_keys: Vec<Uint256>,
    pub nonce: u64,
    pub sender: ExecutionAddress,
    pub frames: Vec<Frame>,
    pub fees: FrameTxFees,
    pub blob_versioned_hashes: Vec<Bytes32>,
}

/// `TransactionPayload(CompatibleUnion({0x01: BasicFrameTransactionPayload}))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransactionPayload {
    Basic(BasicFrameTransactionPayload),
}

/// `Transaction(Container)` — full EIP-8141 frame transaction with proofs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transaction {
    pub payload: TransactionPayload,
    pub proofs: Vec<Vec<u8>>,
}

/// `Log(Container)` for EIP-8141 frame receipts.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Log {
    pub address: ExecutionAddress,
    pub topics: Vec<Bytes32>,
    pub data: Vec<u8>,
}

/// `BasicFrameReceipt(ProgressiveContainer(active_fields=[1, 1, 1]))`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BasicFrameReceipt {
    pub status: u8,
    pub gas_used: FrameGasAmounts,
    pub logs: Vec<Log>,
}

/// `FrameReceipt(CompatibleUnion({0x01: BasicFrameReceipt}))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameReceipt {
    Basic(BasicFrameReceipt),
}

/// `FrameTransactionReceipt(ProgressiveContainer(active_fields=[1, 1, 1]))`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FrameTransactionReceipt {
    pub cumulative_gas_used: u64,
    pub payer: ExecutionAddress,
    pub frame_receipts: Vec<FrameReceipt>,
}

/// `Receipt(CompatibleUnion({0x01: FrameTransactionReceipt}))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Receipt {
    FrameTx(FrameTransactionReceipt),
}

// ---------------------------------------------------------------------------
// Low-level canonical decoding helpers
// ---------------------------------------------------------------------------

#[inline]
fn check_ssz_len(data: &[u8]) -> Result<(), Merkle40Error> {
    if (data.len() as u64) >= MAX_SSZ_BYTES {
        return Err(Merkle40Error::InvalidEncoding);
    }
    Ok(())
}

#[inline]
fn read_u32_le(data: &[u8], offset: usize) -> usize {
    let b0 = data[offset] as u32;
    let b1 = (data[offset + 1] as u32) << 8;
    let b2 = (data[offset + 2] as u32) << 16;
    let b3 = (data[offset + 3] as u32) << 24;
    (b0 | b1 | b2 | b3) as usize
}

#[inline]
fn read_u64_le(data: &[u8], offset: usize) -> u64 {
    let mut bytes = [0u8; 8];
    let mut i = 0;
    while i < 8 {
        bytes[i] = data[offset + i];
        i += 1;
    }
    u64::from_le_bytes(bytes)
}

#[inline]
fn read_bytes20(data: &[u8], offset: usize) -> [u8; 20] {
    let mut out = [0u8; 20];
    let mut i = 0;
    while i < 20 {
        out[i] = data[offset + i];
        i += 1;
    }
    out
}

#[inline]
fn read_bytes32(data: &[u8], offset: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        out[i] = data[offset + i];
        i += 1;
    }
    out
}

fn copy_bytes(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    let mut i = 0;
    while i < data.len() {
        out.push(data[i]);
        i += 1;
    }
    out
}

fn decode_uint256_list(data: &[u8]) -> Result<Vec<Uint256>, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() % 32 != 0 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let count = data.len() / 32;
    let mut out = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        out.push(Uint256(read_bytes32(data, i * 32)));
        i += 1;
    }
    Ok(out)
}

fn decode_bytes32_list(data: &[u8], limit: Option<usize>) -> Result<Vec<Bytes32>, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() % 32 != 0 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let count = data.len() / 32;
    if let Some(lim) = limit {
        if count > lim {
            return Err(Merkle40Error::InvalidEncoding);
        }
    }
    let mut out = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        out.push(read_bytes32(data, i * 32));
        i += 1;
    }
    Ok(out)
}

fn decode_var_list_offsets(data: &[u8]) -> Result<Vec<usize>, Merkle40Error> {
    check_ssz_len(data)?;
    if data.is_empty() {
        return Ok(Vec::new());
    }
    if data.len() < 4 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let first = read_u32_le(data, 0);
    if first < 4 || first % 4 != 0 || first > data.len() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let count = first / 4;
    let mut offsets = Vec::with_capacity(count);
    offsets.push(first);
    let mut prev = first;
    let mut i = 1;
    let mut valid = true;
    while i < count && valid {
        let off = read_u32_le(data, i * 4);
        if off < prev || off > data.len() {
            valid = false;
        } else {
            offsets.push(off);
            prev = off;
            i += 1;
        }
    }
    if !valid {
        return Err(Merkle40Error::InvalidEncoding);
    }
    Ok(offsets)
}

/// Bytes a `Frame` takes at least in a list: its offset, the selector and the fixed part of
/// `BasicFrame`.
const MIN_FRAME_ITEM: usize = 4 + 1 + 74;
/// Bytes a `Log` takes at least in a list: its offset and its fixed part.
const MIN_LOG_ITEM: usize = 4 + 28;
/// Bytes a `FrameReceipt` takes at least in a list: its offset, the selector and the fixed part
/// of `BasicFrameReceipt`.
const MIN_FRAME_RECEIPT_ITEM: usize = 4 + 1 + 21;

/// Capacity to reserve for a list of `count` items read from `len` bytes, when an item takes at
/// least `min_item` bytes.
///
/// `count` comes from the offset table, where an item costs the sender 4 bytes, while a decoded
/// item is far larger. A list that decodes has `count <= len / min_item`, so it gets exactly
/// `count`. Any other input gets at most what its length can account for, instead of a
/// reservation many times its size before the first item is checked.
fn list_capacity(count: usize, len: usize, min_item: usize) -> usize {
    let max = len / min_item;
    if count < max {
        count
    } else {
        max
    }
}

// ---------------------------------------------------------------------------
// Canonical SSZ decoders for EIP-8141 Transaction & Receipt
// ---------------------------------------------------------------------------

/// Canonically decode `FrameGasAmounts` (16 bytes).
pub fn decode_frame_gas_amounts(data: &[u8]) -> Result<FrameGasAmounts, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() != 16 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    Ok(FrameGasAmounts {
        execution: read_u64_le(data, 0),
        state: read_u64_le(data, 8),
    })
}

/// Canonically decode `BasicFrame` (fixed part = 74 bytes).
pub fn decode_basic_frame(data: &[u8]) -> Result<BasicFrame, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() < 74 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let data_offset = read_u32_le(data, 70);
    if data_offset != 74 || data_offset > data.len() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let mode = data[0];
    let flags = data[1];
    let target = read_bytes20(data, 2);
    let limits = FrameGasAmounts {
        execution: read_u64_le(data, 22),
        state: read_u64_le(data, 30),
    };
    let value = Uint256(read_bytes32(data, 38));
    let payload_data = copy_bytes(&data[data_offset..]);
    Ok(BasicFrame {
        mode,
        flags,
        target,
        limits,
        value,
        data: payload_data,
    })
}

/// Canonically decode `Frame` (`CompatibleUnion({0x01: BasicFrame})`).
pub fn decode_frame(data: &[u8]) -> Result<Frame, Merkle40Error> {
    if data.is_empty() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    if data[0] != UNION_SELECTOR_BASIC {
        return Err(Merkle40Error::InvalidSelector);
    }
    let inner = decode_basic_frame(&data[1..])?;
    Ok(Frame::Basic(inner))
}

/// Canonically decode `FrameTxFees` (64 bytes).
pub fn decode_frame_tx_fees(data: &[u8]) -> Result<FrameTxFees, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() != 64 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    Ok(FrameTxFees {
        max_fee: Uint256(read_bytes32(data, 0)),
        max_priority_fee_per_gas: Uint256(read_bytes32(data, 32)),
    })
}

/// Canonically decode `BasicFrameTransactionPayload` (fixed part = 136 bytes).
pub fn decode_basic_tx_payload(data: &[u8]) -> Result<BasicFrameTransactionPayload, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() < 136 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let off_nonce_keys = read_u32_le(data, 32);
    let off_frames = read_u32_le(data, 64);
    let off_blobs = read_u32_le(data, 132);
    if off_nonce_keys != 136
        || off_frames < off_nonce_keys
        || off_blobs < off_frames
        || off_blobs > data.len()
    {
        return Err(Merkle40Error::InvalidEncoding);
    }

    let chain_id = Uint256(read_bytes32(data, 0));
    let nonce = read_u64_le(data, 36);
    let sender = read_bytes20(data, 44);
    let fees = FrameTxFees {
        max_fee: Uint256(read_bytes32(data, 68)),
        max_priority_fee_per_gas: Uint256(read_bytes32(data, 100)),
    };

    let nonce_keys = decode_uint256_list(&data[off_nonce_keys..off_frames])?;

    let frames_slice = &data[off_frames..off_blobs];
    let frame_offsets = decode_var_list_offsets(frames_slice)?;
    let mut frames = Vec::with_capacity(list_capacity(
        frame_offsets.len(),
        frames_slice.len(),
        MIN_FRAME_ITEM,
    ));
    let mut i = 0;
    let mut err: Option<Merkle40Error> = None;
    while i < frame_offsets.len() && err.is_none() {
        let start = frame_offsets[i];
        let end = if i + 1 < frame_offsets.len() {
            frame_offsets[i + 1]
        } else {
            frames_slice.len()
        };
        match decode_frame(&frames_slice[start..end]) {
            Ok(f) => frames.push(f),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }

    let blob_versioned_hashes = decode_bytes32_list(&data[off_blobs..], None)?;

    Ok(BasicFrameTransactionPayload {
        chain_id,
        nonce_keys,
        nonce,
        sender,
        frames,
        fees,
        blob_versioned_hashes,
    })
}

/// Canonically decode `TransactionPayload` (`CompatibleUnion({0x01: BasicFrameTransactionPayload})`).
pub fn decode_transaction_payload(data: &[u8]) -> Result<TransactionPayload, Merkle40Error> {
    if data.is_empty() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    if data[0] != UNION_SELECTOR_BASIC {
        return Err(Merkle40Error::InvalidSelector);
    }
    let inner = decode_basic_tx_payload(&data[1..])?;
    Ok(TransactionPayload::Basic(inner))
}

/// Canonically decode `Transaction` (fixed part = 8 bytes).
pub fn decode_transaction(data: &[u8]) -> Result<Transaction, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() < 8 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let off_payload = read_u32_le(data, 0);
    let off_proofs = read_u32_le(data, 4);
    if off_payload != 8 || off_proofs < off_payload || off_proofs > data.len() {
        return Err(Merkle40Error::InvalidEncoding);
    }

    let payload = decode_transaction_payload(&data[off_payload..off_proofs])?;

    let proofs_slice = &data[off_proofs..];
    let proof_offsets = decode_var_list_offsets(proofs_slice)?;
    let mut proofs = Vec::with_capacity(proof_offsets.len());
    let mut i = 0;
    while i < proof_offsets.len() {
        let start = proof_offsets[i];
        let end = if i + 1 < proof_offsets.len() {
            proof_offsets[i + 1]
        } else {
            proofs_slice.len()
        };
        let item = &proofs_slice[start..end];
        proofs.push(copy_bytes(item));
        i += 1;
    }

    Ok(Transaction { payload, proofs })
}

/// Canonically decode `Log` (fixed part = 28 bytes).
pub fn decode_log(data: &[u8]) -> Result<Log, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() < 28 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let off_topics = read_u32_le(data, 20);
    let off_data = read_u32_le(data, 24);
    if off_topics != 28 || off_data < off_topics || off_data > data.len() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let address = read_bytes20(data, 0);
    let topics = decode_bytes32_list(&data[off_topics..off_data], Some(MAX_TOPICS_PER_LOG))?;
    let log_data = copy_bytes(&data[off_data..]);
    Ok(Log {
        address,
        topics,
        data: log_data,
    })
}

/// Canonically decode `BasicFrameReceipt` (fixed part = 21 bytes).
pub fn decode_basic_frame_receipt(data: &[u8]) -> Result<BasicFrameReceipt, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() < 21 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let off_logs = read_u32_le(data, 17);
    if off_logs != 21 || off_logs > data.len() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let status = data[0];
    let gas_used = FrameGasAmounts {
        execution: read_u64_le(data, 1),
        state: read_u64_le(data, 9),
    };
    let logs_slice = &data[off_logs..];
    let log_offsets = decode_var_list_offsets(logs_slice)?;
    let mut logs = Vec::with_capacity(list_capacity(
        log_offsets.len(),
        logs_slice.len(),
        MIN_LOG_ITEM,
    ));
    let mut i = 0;
    let mut err: Option<Merkle40Error> = None;
    while i < log_offsets.len() && err.is_none() {
        let start = log_offsets[i];
        let end = if i + 1 < log_offsets.len() {
            log_offsets[i + 1]
        } else {
            logs_slice.len()
        };
        match decode_log(&logs_slice[start..end]) {
            Ok(l) => logs.push(l),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    Ok(BasicFrameReceipt {
        status,
        gas_used,
        logs,
    })
}

/// Canonically decode `FrameReceipt` (`CompatibleUnion({0x01: BasicFrameReceipt})`).
pub fn decode_frame_receipt(data: &[u8]) -> Result<FrameReceipt, Merkle40Error> {
    if data.is_empty() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    if data[0] != UNION_SELECTOR_BASIC {
        return Err(Merkle40Error::InvalidSelector);
    }
    let inner = decode_basic_frame_receipt(&data[1..])?;
    Ok(FrameReceipt::Basic(inner))
}

/// Canonically decode `FrameTransactionReceipt` (fixed part = 32 bytes).
pub fn decode_frame_tx_receipt(data: &[u8]) -> Result<FrameTransactionReceipt, Merkle40Error> {
    check_ssz_len(data)?;
    if data.len() < 32 {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let off_receipts = read_u32_le(data, 28);
    if off_receipts != 32 || off_receipts > data.len() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    let cumulative_gas_used = read_u64_le(data, 0);
    let payer = read_bytes20(data, 8);
    let rec_slice = &data[off_receipts..];
    let rec_offsets = decode_var_list_offsets(rec_slice)?;
    let mut frame_receipts = Vec::with_capacity(list_capacity(
        rec_offsets.len(),
        rec_slice.len(),
        MIN_FRAME_RECEIPT_ITEM,
    ));
    let mut i = 0;
    let mut err: Option<Merkle40Error> = None;
    while i < rec_offsets.len() && err.is_none() {
        let start = rec_offsets[i];
        let end = if i + 1 < rec_offsets.len() {
            rec_offsets[i + 1]
        } else {
            rec_slice.len()
        };
        match decode_frame_receipt(&rec_slice[start..end]) {
            Ok(r) => frame_receipts.push(r),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    Ok(FrameTransactionReceipt {
        cumulative_gas_used,
        payer,
        frame_receipts,
    })
}

/// Canonically decode `Receipt` (`CompatibleUnion({0x01: FrameTransactionReceipt})`).
pub fn decode_receipt(data: &[u8]) -> Result<Receipt, Merkle40Error> {
    if data.is_empty() {
        return Err(Merkle40Error::InvalidEncoding);
    }
    if data[0] != UNION_SELECTOR_BASIC {
        return Err(Merkle40Error::InvalidSelector);
    }
    let inner = decode_frame_tx_receipt(&data[1..])?;
    Ok(Receipt::FrameTx(inner))
}

// ---------------------------------------------------------------------------
// 40-byte SSZ HashTreeRoot for EIP-8141 Transaction & Receipt
// ---------------------------------------------------------------------------

/// 40-byte SSZ root of `FrameGasAmounts`.
pub fn frame_gas_amounts_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    gas: &FrameGasAmounts,
) -> Result<Node40, Merkle40Error> {
    let fields = [
        gas.execution.hash_tree_root_40(hasher, mode),
        gas.state.hash_tree_root_40(hasher, mode),
    ];
    let root = merkleize_progressive_40(hasher, &fields);
    mix_in_active_fields_40(hasher, &root, &[true, true])
}

/// 40-byte SSZ root of `BasicFrame`.
pub fn basic_frame_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    frame: &BasicFrame,
) -> Result<Node40, Merkle40Error> {
    let fields = [
        frame.mode.hash_tree_root_40(hasher, mode),
        frame.flags.hash_tree_root_40(hasher, mode),
        frame.target.hash_tree_root_40(hasher, mode),
        frame_gas_amounts_root_40(hasher, mode, &frame.limits)?,
        frame.value.hash_tree_root_40(hasher, mode),
        progressive_byte_list_root_40(hasher, mode, &frame.data),
    ];
    let root = merkleize_progressive_40(hasher, &fields);
    mix_in_active_fields_40(hasher, &root, &[true, true, true, true, true, true])
}

/// 40-byte SSZ root of `Frame`.
pub fn frame_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    frame: &Frame,
) -> Result<Node40, Merkle40Error> {
    match frame {
        Frame::Basic(inner) => {
            let inner_root = basic_frame_root_40(hasher, mode, inner)?;
            mix_in_selector_40(hasher, &inner_root, UNION_SELECTOR_BASIC)
        }
    }
}

/// 40-byte SSZ root of `FrameTxFees`.
pub fn frame_tx_fees_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    fees: &FrameTxFees,
) -> Result<Node40, Merkle40Error> {
    let fields = [
        fees.max_fee.hash_tree_root_40(hasher, mode),
        fees.max_priority_fee_per_gas
            .hash_tree_root_40(hasher, mode),
    ];
    let root = merkleize_progressive_40(hasher, &fields);
    mix_in_active_fields_40(hasher, &root, &[true, true])
}

/// 40-byte SSZ root of `BasicFrameTransactionPayload`.
pub fn basic_tx_payload_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    payload: &BasicFrameTransactionPayload,
) -> Result<Node40, Merkle40Error> {
    let mut frame_roots = Vec::with_capacity(payload.frames.len());
    let mut i = 0;
    let mut err: Option<Merkle40Error> = None;
    while i < payload.frames.len() && err.is_none() {
        match frame_root_40(hasher, mode, &payload.frames[i]) {
            Ok(r) => frame_roots.push(r),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    let frames_tree = merkleize_progressive_40(hasher, &frame_roots);
    let frames_root = mix_in_length_40(hasher, &frames_tree, payload.frames.len());

    let fields = [
        payload.chain_id.hash_tree_root_40(hasher, mode),
        progressive_uint256_list_root_40(hasher, mode, &payload.nonce_keys),
        payload.nonce.hash_tree_root_40(hasher, mode),
        payload.sender.hash_tree_root_40(hasher, mode),
        frames_root,
        frame_tx_fees_root_40(hasher, mode, &payload.fees)?,
        progressive_bytes32_list_root_40(hasher, &payload.blob_versioned_hashes),
    ];
    let root = merkleize_progressive_40(hasher, &fields);
    mix_in_active_fields_40(hasher, &root, &[true, true, true, true, true, true, true])
}

/// 40-byte SSZ root of `TransactionPayload`.
pub fn transaction_payload_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    payload: &TransactionPayload,
) -> Result<Node40, Merkle40Error> {
    match payload {
        TransactionPayload::Basic(inner) => {
            let inner_root = basic_tx_payload_root_40(hasher, mode, inner)?;
            mix_in_selector_40(hasher, &inner_root, UNION_SELECTOR_BASIC)
        }
    }
}

/// 40-byte SSZ root of `Transaction`.
pub fn transaction_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    tx: &Transaction,
) -> Result<Node40, Merkle40Error> {
    let payload_root = transaction_payload_root_40(hasher, mode, &tx.payload)?;
    let mut proof_roots = Vec::with_capacity(tx.proofs.len());
    let mut i = 0;
    while i < tx.proofs.len() {
        proof_roots.push(progressive_byte_list_root_40(hasher, mode, &tx.proofs[i]));
        i += 1;
    }
    let proofs_tree = merkleize_progressive_40(hasher, &proof_roots);
    let proofs_root = mix_in_length_40(hasher, &proofs_tree, tx.proofs.len());
    let fields = [payload_root, proofs_root];
    merkleize_40(hasher, &fields, Some(2))
}

/// 40-byte SSZ root of `Log`.
pub fn log_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    log: &Log,
) -> Result<Node40, Merkle40Error> {
    let fields = [
        log.address.hash_tree_root_40(hasher, mode),
        bounded_bytes32_list_root_40(hasher, &log.topics, MAX_TOPICS_PER_LOG)?,
        progressive_byte_list_root_40(hasher, mode, &log.data),
    ];
    merkleize_40(hasher, &fields, Some(3))
}

/// 40-byte SSZ root of `BasicFrameReceipt`.
pub fn basic_frame_receipt_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    rec: &BasicFrameReceipt,
) -> Result<Node40, Merkle40Error> {
    let mut log_roots = Vec::with_capacity(rec.logs.len());
    let mut i = 0;
    let mut err: Option<Merkle40Error> = None;
    while i < rec.logs.len() && err.is_none() {
        match log_root_40(hasher, mode, &rec.logs[i]) {
            Ok(r) => log_roots.push(r),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    let logs_tree = merkleize_progressive_40(hasher, &log_roots);
    let logs_root = mix_in_length_40(hasher, &logs_tree, rec.logs.len());

    let fields = [
        rec.status.hash_tree_root_40(hasher, mode),
        frame_gas_amounts_root_40(hasher, mode, &rec.gas_used)?,
        logs_root,
    ];
    let root = merkleize_progressive_40(hasher, &fields);
    mix_in_active_fields_40(hasher, &root, &[true, true, true])
}

/// 40-byte SSZ root of `FrameReceipt`.
pub fn frame_receipt_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    rec: &FrameReceipt,
) -> Result<Node40, Merkle40Error> {
    match rec {
        FrameReceipt::Basic(inner) => {
            let inner_root = basic_frame_receipt_root_40(hasher, mode, inner)?;
            mix_in_selector_40(hasher, &inner_root, UNION_SELECTOR_BASIC)
        }
    }
}

/// 40-byte SSZ root of `FrameTransactionReceipt`.
pub fn frame_tx_receipt_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    rec: &FrameTransactionReceipt,
) -> Result<Node40, Merkle40Error> {
    let mut rec_roots = Vec::with_capacity(rec.frame_receipts.len());
    let mut i = 0;
    let mut err: Option<Merkle40Error> = None;
    while i < rec.frame_receipts.len() && err.is_none() {
        match frame_receipt_root_40(hasher, mode, &rec.frame_receipts[i]) {
            Ok(r) => rec_roots.push(r),
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    if let Some(e) = err {
        return Err(e);
    }
    let recs_tree = merkleize_progressive_40(hasher, &rec_roots);
    let recs_root = mix_in_length_40(hasher, &recs_tree, rec.frame_receipts.len());

    let fields = [
        rec.cumulative_gas_used.hash_tree_root_40(hasher, mode),
        rec.payer.hash_tree_root_40(hasher, mode),
        recs_root,
    ];
    let root = merkleize_progressive_40(hasher, &fields);
    mix_in_active_fields_40(hasher, &root, &[true, true, true])
}

/// 40-byte SSZ root of `Receipt`.
pub fn receipt_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    rec: &Receipt,
) -> Result<Node40, Merkle40Error> {
    match rec {
        Receipt::FrameTx(inner) => {
            let inner_root = frame_tx_receipt_root_40(hasher, mode, inner)?;
            mix_in_selector_40(hasher, &inner_root, UNION_SELECTOR_BASIC)
        }
    }
}

// ---------------------------------------------------------------------------
// Checked canonical byte-slice -> 40-byte root entry points (all 4 configs)
// ---------------------------------------------------------------------------

/// Canonically decode an EIP-8141 `Transaction` from `raw` and compute its 40-byte SSZ root.
pub fn checked_transaction_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    raw: &[u8],
) -> Result<Node40, Merkle40Error> {
    let tx = decode_transaction(raw)?;
    transaction_root_40(hasher, mode, &tx)
}

/// Canonically decode an EIP-8141 `Receipt` from `raw` and compute its 40-byte SSZ root.
pub fn checked_receipt_root_40<H: MerkleHasher40>(
    hasher: &H,
    mode: PackingMode40,
    raw: &[u8],
) -> Result<Node40, Merkle40Error> {
    let rec = decode_receipt(raw)?;
    receipt_root_40(hasher, mode, &rec)
}

/// Checked EIP-8141 `Transaction` root: SHAKE256-320 + `padded32`.
#[cfg(feature = "shake256-40")]
pub fn checked_tx_root_shake256_padded32(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_transaction_root_40(&Shake256Hasher40, PackingMode40::Padded32, raw)
}

/// Checked EIP-8141 `Transaction` root: SHAKE256-320 + `packed40`.
#[cfg(feature = "shake256-40")]
pub fn checked_tx_root_shake256_packed40(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_transaction_root_40(&Shake256Hasher40, PackingMode40::Packed40, raw)
}

/// Checked EIP-8141 `Transaction` root: Keccak-320 + `padded32`.
#[cfg(feature = "keccak-40")]
pub fn checked_tx_root_keccak320_padded32(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_transaction_root_40(&Keccak40Hasher, PackingMode40::Padded32, raw)
}

/// Checked EIP-8141 `Transaction` root: Keccak-320 + `packed40`.
#[cfg(feature = "keccak-40")]
pub fn checked_tx_root_keccak320_packed40(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_transaction_root_40(&Keccak40Hasher, PackingMode40::Packed40, raw)
}

/// Checked EIP-8141 `Receipt` root: SHAKE256-320 + `padded32`.
#[cfg(feature = "shake256-40")]
pub fn checked_receipt_root_shake256_padded32(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_receipt_root_40(&Shake256Hasher40, PackingMode40::Padded32, raw)
}

/// Checked EIP-8141 `Receipt` root: SHAKE256-320 + `packed40`.
#[cfg(feature = "shake256-40")]
pub fn checked_receipt_root_shake256_packed40(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_receipt_root_40(&Shake256Hasher40, PackingMode40::Packed40, raw)
}

/// Checked EIP-8141 `Receipt` root: Keccak-320 + `padded32`.
#[cfg(feature = "keccak-40")]
pub fn checked_receipt_root_keccak320_padded32(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_receipt_root_40(&Keccak40Hasher, PackingMode40::Padded32, raw)
}

/// Checked EIP-8141 `Receipt` root: Keccak-320 + `packed40`.
#[cfg(feature = "keccak-40")]
pub fn checked_receipt_root_keccak320_packed40(raw: &[u8]) -> Result<Node40, Merkle40Error> {
    checked_receipt_root_40(&Keccak40Hasher, PackingMode40::Packed40, raw)
}

// ---------------------------------------------------------------------------
// Canonical SSZ encoders for EIP-8141 Transaction & Receipt
// ---------------------------------------------------------------------------

fn encode_var_list(items: &[Vec<u8>]) -> Vec<u8> {
    if items.is_empty() {
        return Vec::new();
    }
    let table_len = items.len() * 4;
    let mut total = table_len;
    let mut i = 0;
    while i < items.len() {
        total += items[i].len();
        i += 1;
    }
    let mut out = Vec::with_capacity(total);
    let mut off = table_len;
    let mut j = 0;
    while j < items.len() {
        let le = (off as u32).to_le_bytes();
        out.extend_from_slice(&le);
        off += items[j].len();
        j += 1;
    }
    let mut k = 0;
    while k < items.len() {
        out.extend_from_slice(&items[k]);
        k += 1;
    }
    out
}

/// Canonically SSZ-encode `BasicFrame`.
pub fn encode_basic_frame(frame: &BasicFrame) -> Vec<u8> {
    let mut out = Vec::with_capacity(74 + frame.data.len());
    out.push(frame.mode);
    out.push(frame.flags);
    out.extend_from_slice(&frame.target);
    out.extend_from_slice(&frame.limits.execution.to_le_bytes());
    out.extend_from_slice(&frame.limits.state.to_le_bytes());
    out.extend_from_slice(&frame.value.0);
    out.extend_from_slice(&74u32.to_le_bytes());
    out.extend_from_slice(&frame.data);
    out
}

/// Canonically SSZ-encode `Frame`.
pub fn encode_frame(frame: &Frame) -> Vec<u8> {
    match frame {
        Frame::Basic(inner) => {
            let body = encode_basic_frame(inner);
            let mut out = Vec::with_capacity(1 + body.len());
            out.push(UNION_SELECTOR_BASIC);
            out.extend_from_slice(&body);
            out
        }
    }
}

/// Canonically SSZ-encode `BasicFrameTransactionPayload`.
pub fn encode_basic_tx_payload(payload: &BasicFrameTransactionPayload) -> Vec<u8> {
    let mut nonce_keys_bytes = Vec::with_capacity(payload.nonce_keys.len() * 32);
    let mut i = 0;
    while i < payload.nonce_keys.len() {
        nonce_keys_bytes.extend_from_slice(&payload.nonce_keys[i].0);
        i += 1;
    }

    let mut enc_frames = Vec::with_capacity(payload.frames.len());
    let mut j = 0;
    while j < payload.frames.len() {
        enc_frames.push(encode_frame(&payload.frames[j]));
        j += 1;
    }
    let frames_bytes = encode_var_list(&enc_frames);

    let mut blobs_bytes = Vec::with_capacity(payload.blob_versioned_hashes.len() * 32);
    let mut k = 0;
    while k < payload.blob_versioned_hashes.len() {
        blobs_bytes.extend_from_slice(&payload.blob_versioned_hashes[k]);
        k += 1;
    }

    let off_nonce_keys: u32 = 136;
    let off_frames: u32 = off_nonce_keys + nonce_keys_bytes.len() as u32;
    let off_blobs: u32 = off_frames + frames_bytes.len() as u32;

    let mut out =
        Vec::with_capacity(136 + nonce_keys_bytes.len() + frames_bytes.len() + blobs_bytes.len());
    out.extend_from_slice(&payload.chain_id.0);
    out.extend_from_slice(&off_nonce_keys.to_le_bytes());
    out.extend_from_slice(&payload.nonce.to_le_bytes());
    out.extend_from_slice(&payload.sender);
    out.extend_from_slice(&off_frames.to_le_bytes());
    out.extend_from_slice(&payload.fees.max_fee.0);
    out.extend_from_slice(&payload.fees.max_priority_fee_per_gas.0);
    out.extend_from_slice(&off_blobs.to_le_bytes());
    out.extend_from_slice(&nonce_keys_bytes);
    out.extend_from_slice(&frames_bytes);
    out.extend_from_slice(&blobs_bytes);
    out
}

/// Canonically SSZ-encode `TransactionPayload`.
pub fn encode_transaction_payload(payload: &TransactionPayload) -> Vec<u8> {
    match payload {
        TransactionPayload::Basic(inner) => {
            let body = encode_basic_tx_payload(inner);
            let mut out = Vec::with_capacity(1 + body.len());
            out.push(UNION_SELECTOR_BASIC);
            out.extend_from_slice(&body);
            out
        }
    }
}

/// Canonically SSZ-encode `Transaction`.
pub fn encode_transaction(tx: &Transaction) -> Vec<u8> {
    let payload_bytes = encode_transaction_payload(&tx.payload);
    let proofs_bytes = encode_var_list(&tx.proofs);
    let off_payload: u32 = 8;
    let off_proofs: u32 = off_payload + payload_bytes.len() as u32;
    let mut out = Vec::with_capacity(8 + payload_bytes.len() + proofs_bytes.len());
    out.extend_from_slice(&off_payload.to_le_bytes());
    out.extend_from_slice(&off_proofs.to_le_bytes());
    out.extend_from_slice(&payload_bytes);
    out.extend_from_slice(&proofs_bytes);
    out
}

/// Canonically SSZ-encode `Log`.
pub fn encode_log(log: &Log) -> Vec<u8> {
    let mut topics_bytes = Vec::with_capacity(log.topics.len() * 32);
    let mut i = 0;
    while i < log.topics.len() {
        topics_bytes.extend_from_slice(&log.topics[i]);
        i += 1;
    }
    let off_topics: u32 = 28;
    let off_data: u32 = off_topics + topics_bytes.len() as u32;
    let mut out = Vec::with_capacity(28 + topics_bytes.len() + log.data.len());
    out.extend_from_slice(&log.address);
    out.extend_from_slice(&off_topics.to_le_bytes());
    out.extend_from_slice(&off_data.to_le_bytes());
    out.extend_from_slice(&topics_bytes);
    out.extend_from_slice(&log.data);
    out
}

/// Canonically SSZ-encode `BasicFrameReceipt`.
pub fn encode_basic_frame_receipt(rec: &BasicFrameReceipt) -> Vec<u8> {
    let mut enc_logs = Vec::with_capacity(rec.logs.len());
    let mut i = 0;
    while i < rec.logs.len() {
        enc_logs.push(encode_log(&rec.logs[i]));
        i += 1;
    }
    let logs_bytes = encode_var_list(&enc_logs);
    let mut out = Vec::with_capacity(21 + logs_bytes.len());
    out.push(rec.status);
    out.extend_from_slice(&rec.gas_used.execution.to_le_bytes());
    out.extend_from_slice(&rec.gas_used.state.to_le_bytes());
    out.extend_from_slice(&21u32.to_le_bytes());
    out.extend_from_slice(&logs_bytes);
    out
}

/// Canonically SSZ-encode `FrameReceipt`.
pub fn encode_frame_receipt(rec: &FrameReceipt) -> Vec<u8> {
    match rec {
        FrameReceipt::Basic(inner) => {
            let body = encode_basic_frame_receipt(inner);
            let mut out = Vec::with_capacity(1 + body.len());
            out.push(UNION_SELECTOR_BASIC);
            out.extend_from_slice(&body);
            out
        }
    }
}

/// Canonically SSZ-encode `FrameTransactionReceipt`.
pub fn encode_frame_tx_receipt(rec: &FrameTransactionReceipt) -> Vec<u8> {
    let mut enc_recs = Vec::with_capacity(rec.frame_receipts.len());
    let mut i = 0;
    while i < rec.frame_receipts.len() {
        enc_recs.push(encode_frame_receipt(&rec.frame_receipts[i]));
        i += 1;
    }
    let recs_bytes = encode_var_list(&enc_recs);
    let mut out = Vec::with_capacity(32 + recs_bytes.len());
    out.extend_from_slice(&rec.cumulative_gas_used.to_le_bytes());
    out.extend_from_slice(&rec.payer);
    out.extend_from_slice(&32u32.to_le_bytes());
    out.extend_from_slice(&recs_bytes);
    out
}

/// Canonically SSZ-encode `Receipt`.
pub fn encode_receipt(rec: &Receipt) -> Vec<u8> {
    match rec {
        Receipt::FrameTx(inner) => {
            let body = encode_frame_tx_receipt(inner);
            let mut out = Vec::with_capacity(1 + body.len());
            out.push(UNION_SELECTOR_BASIC);
            out.extend_from_slice(&body);
            out
        }
    }
}

/// Helper keeping `lift_chunk_32_to_40` reachable for standalone checks.
#[allow(dead_code)]
fn _keep_lift(x: &[u8; 32]) -> Node40 {
    lift_chunk_32_to_40(x)
}

#[cfg(all(test, feature = "shake256-40", feature = "keccak-40"))]
mod tests {
    use super::*;

    fn sample_tx() -> Transaction {
        let mut chain_id = [0u8; 32];
        chain_id[0] = 1;
        let mut max_fee = [0u8; 32];
        max_fee[0] = 0x10;
        let mut max_prio = [0u8; 32];
        max_prio[0] = 0x02;
        let mut val = [0u8; 32];
        val[0] = 0x55;

        let f0 = Frame::Basic(BasicFrame {
            mode: 3,
            flags: 0,
            target: [0x81; 20],
            limits: FrameGasAmounts {
                execution: 50_000,
                state: 0,
            },
            value: Uint256([0u8; 32]),
            data: vec![0xaa; 68],
        });
        let f1 = Frame::Basic(BasicFrame {
            mode: 2,
            flags: 1,
            target: [0x42; 20],
            limits: FrameGasAmounts {
                execution: 100_000,
                state: 10_000,
            },
            value: Uint256(val),
            data: (0u8..45u8).collect(),
        });

        Transaction {
            payload: TransactionPayload::Basic(BasicFrameTransactionPayload {
                chain_id: Uint256(chain_id),
                nonce_keys: vec![Uint256([0x11; 32]), Uint256([0x22; 32])],
                nonce: 7,
                sender: [0x12; 20],
                frames: vec![f0, f1],
                fees: FrameTxFees {
                    max_fee: Uint256(max_fee),
                    max_priority_fee_per_gas: Uint256(max_prio),
                },
                blob_versioned_hashes: vec![[0x01; 32]],
            }),
            proofs: vec![vec![0xde; 48]],
        }
    }

    #[test]
    fn transaction_roundtrip_and_all_four_configs_distinct() {
        let tx = sample_tx();
        let raw = encode_transaction(&tx);
        let decoded = decode_transaction(&raw).expect("canonical tx must decode");
        assert_eq!(decoded, tx);

        let r_sp32 = checked_tx_root_shake256_padded32(&raw).unwrap();
        let r_sp40 = checked_tx_root_shake256_packed40(&raw).unwrap();
        let r_kp32 = checked_tx_root_keccak320_padded32(&raw).unwrap();
        let r_kp40 = checked_tx_root_keccak320_packed40(&raw).unwrap();

        let all = [r_sp32, r_sp40, r_kp32, r_kp40];
        for i in 0..4 {
            for j in (i + 1)..4 {
                assert_ne!(all[i], all[j], "configs {i} and {j} must be distinct");
            }
        }
    }

    #[test]
    fn receipt_roundtrip_and_all_four_configs_distinct() {
        let rec = Receipt::FrameTx(FrameTransactionReceipt {
            cumulative_gas_used: 123_456,
            payer: [0x33; 20],
            frame_receipts: vec![FrameReceipt::Basic(BasicFrameReceipt {
                status: 1,
                gas_used: FrameGasAmounts {
                    execution: 21_000,
                    state: 500,
                },
                logs: vec![Log {
                    address: [0x44; 20],
                    topics: vec![[0x55; 32], [0x66; 32]],
                    data: vec![0x77; 41],
                }],
            })],
        });
        let raw = encode_receipt(&rec);
        let decoded = decode_receipt(&raw).expect("canonical receipt must decode");
        assert_eq!(decoded, rec);

        let r_sp32 = checked_receipt_root_shake256_padded32(&raw).unwrap();
        let r_sp40 = checked_receipt_root_shake256_packed40(&raw).unwrap();
        let r_kp32 = checked_receipt_root_keccak320_padded32(&raw).unwrap();
        let r_kp40 = checked_receipt_root_keccak320_packed40(&raw).unwrap();

        let all = [r_sp32, r_sp40, r_kp32, r_kp40];
        for i in 0..4 {
            for j in (i + 1)..4 {
                assert_ne!(all[i], all[j]);
            }
        }
    }

    #[test]
    fn list_capacity_is_exact_for_valid_lists_and_bounded_otherwise() {
        // The constants are the smallest encodings plus the 4-byte offset.
        let frame = Frame::Basic(BasicFrame {
            mode: 0,
            flags: 0,
            target: [0; 20],
            limits: FrameGasAmounts {
                execution: 0,
                state: 0,
            },
            value: Uint256([0; 32]),
            data: vec![],
        });
        let log = Log {
            address: [0; 20],
            topics: vec![],
            data: vec![],
        };
        let receipt = FrameReceipt::Basic(BasicFrameReceipt {
            status: 0,
            gas_used: FrameGasAmounts {
                execution: 0,
                state: 0,
            },
            logs: vec![],
        });
        assert_eq!(encode_frame(&frame).len() + 4, MIN_FRAME_ITEM);
        assert_eq!(encode_log(&log).len() + 4, MIN_LOG_ITEM);
        assert_eq!(
            encode_frame_receipt(&receipt).len() + 4,
            MIN_FRAME_RECEIPT_ITEM
        );

        // A list of smallest items reserves exactly its length.
        assert_eq!(
            list_capacity(1000, 1000 * MIN_FRAME_ITEM, MIN_FRAME_ITEM),
            1000
        );
        assert_eq!(list_capacity(0, 0, MIN_LOG_ITEM), 0);
        // An offset table with nothing after it claims `len / 4` items.
        let len = 1 << 20;
        assert_eq!(
            list_capacity(len / 4, len, MIN_FRAME_ITEM),
            len / MIN_FRAME_ITEM
        );
        assert!(
            list_capacity(len / 4, len, MIN_FRAME_ITEM) * core::mem::size_of::<Frame>() < 2 * len
        );
    }

    #[test]
    fn rejects_a_frame_list_that_is_only_an_offset_table() {
        let mut tx = sample_tx();
        let TransactionPayload::Basic(payload) = &mut tx.payload;
        payload.frames.clear();
        payload.blob_versioned_hashes.clear();
        let mut raw = encode_basic_tx_payload(payload);
        // With no frames and no blob hashes, the frames section is the empty tail.
        assert_eq!(raw.len(), 136 + 64);
        let count: u32 = 4096;
        let table_len = 4 * count;
        for _ in 0..count {
            raw.extend_from_slice(&table_len.to_le_bytes());
        }
        let off_blobs = raw.len() as u32;
        raw[132..136].copy_from_slice(&off_blobs.to_le_bytes());
        assert_eq!(
            decode_basic_tx_payload(&raw),
            Err(Merkle40Error::InvalidEncoding)
        );
    }

    #[test]
    fn rejects_noncanonical_encodings() {
        let tx = sample_tx();
        let raw = encode_transaction(&tx);

        // Wrong first offset
        let mut bad_off = raw.clone();
        bad_off[0] = 9;
        assert_eq!(
            checked_tx_root_shake256_padded32(&bad_off),
            Err(Merkle40Error::InvalidEncoding)
        );

        // Non-monotonic offsets (off_proofs < off_payload)
        let mut bad_mono = raw.clone();
        bad_mono[4..8].copy_from_slice(&4u32.to_le_bytes());
        assert_eq!(
            checked_tx_root_shake256_padded32(&bad_mono),
            Err(Merkle40Error::InvalidEncoding)
        );

        // Bad union selector (0x02 instead of 0x01)
        let mut bad_sel = raw.clone();
        bad_sel[8] = 2;
        assert_eq!(
            checked_tx_root_shake256_padded32(&bad_sel),
            Err(Merkle40Error::InvalidSelector)
        );

        // Truncated input
        assert_eq!(
            checked_tx_root_shake256_padded32(&raw[..7]),
            Err(Merkle40Error::InvalidEncoding)
        );

        // Log with > 4 topics rejected
        let bad_log = Log {
            address: [0x11; 20],
            topics: vec![[0x22; 32]; 5],
            data: vec![],
        };
        let raw_bad_log = encode_log(&bad_log);
        assert_eq!(
            decode_log(&raw_bad_log),
            Err(Merkle40Error::InvalidEncoding)
        );
    }
}
