use alloc::vec::Vec;
use libssz::{DecodeError, SszDecode, SszEncode};
use smallvec::SmallVec;

use crate::bitlist::decoded_bit_len;
use crate::error::IndexError;
use libssz_merkle::{
    merkleize_progressive, mix_in_length, pack_bits, HashTreeRoot, Node, Sha256Hasher,
};

/// A progressive bitlist: ordered variable-length collection of booleans **without limit**.
///
/// Serialization is identical to `Bitlist[N]` (uses delimiter bit).
/// Merkleization uses progressive merkleization (EIP-7916) instead of a fixed binary tree.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProgressiveBitlist {
    bytes: SmallVec<[u8; 64]>,
    len: usize,
}

impl ProgressiveBitlist {
    pub fn new() -> Self {
        Self {
            bytes: SmallVec::new(),
            len: 0,
        }
    }

    pub fn with_length(len: usize) -> Self {
        let byte_len = len.div_ceil(8);
        Self {
            bytes: SmallVec::from_elem(0, byte_len),
            len,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get(&self, index: usize) -> Option<bool> {
        if index >= self.len {
            return None;
        }
        let byte_index = index / 8;
        let bit_index = index % 8;
        Some((self.bytes[byte_index] >> bit_index) & 1 == 1)
    }

    pub fn set(&mut self, index: usize, value: bool) -> Result<bool, IndexError> {
        if index >= self.len {
            return Err(IndexError {
                index,
                len: self.len,
            });
        }
        let byte_index = index / 8;
        let bit_index = index % 8;
        let previous = (self.bytes[byte_index] >> bit_index) & 1 == 1;
        if value {
            self.bytes[byte_index] |= 1 << bit_index;
        } else {
            self.bytes[byte_index] &= !(1 << bit_index);
        }
        Ok(previous)
    }

    /// Appends a bit.
    ///
    /// # Panics
    ///
    /// If the length is already `usize::MAX`, which a 32-bit target reaches after about
    /// 512 MiB of bits.
    pub fn push(&mut self, value: bool) {
        // Checked before any change, so that a release build cannot wrap the length to 0.
        assert!(
            self.len < usize::MAX,
            "ProgressiveBitlist length overflows usize"
        );
        let byte_index = self.len / 8;
        let bit_index = self.len % 8;
        if byte_index >= self.bytes.len() {
            self.bytes.push(0);
        }
        if value {
            self.bytes[byte_index] |= 1 << bit_index;
        }
        self.len += 1;
    }

    /// Returns the underlying data bytes (without delimiter bit).
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Returns the number of bits set to `true`.
    pub fn count_ones(&self) -> usize {
        self.bytes.iter().map(|b| b.count_ones() as usize).sum()
    }
}

impl Default for ProgressiveBitlist {
    fn default() -> Self {
        Self::new()
    }
}

// ── SszEncode: same as Bitlist (with delimiter bit) ──

impl SszEncode for ProgressiveBitlist {
    fn is_fixed_size() -> bool {
        false
    }

    fn fixed_size() -> usize {
        0
    }

    fn encoded_len(&self) -> usize {
        // ceil((len + 1) / 8) bytes for the data and the delimiter bit, written as
        // len / 8 + 1 so that it cannot overflow, even for len == usize::MAX.
        self.len / 8 + 1
    }

    fn ssz_append(&self, buf: &mut Vec<u8>) {
        if self.len == 0 {
            buf.push(1);
            return;
        }

        let encoded_len = self.encoded_len();
        let start = buf.len();
        buf.extend_from_slice(&self.bytes);

        buf.resize(start + encoded_len, 0);

        let delim_byte_index = self.len / 8;
        let delim_bit_index = self.len % 8;
        buf[start + delim_byte_index] |= 1 << delim_bit_index;
    }

    // The trait's default method, written out here unchanged.
    // Aeneas cannot translate an implementation that relies on the default.
    // The default's loop takes the whole implementation, which `impl_def` cannot unroll.
    fn ssz_append_fixed_slice(items: &[Self], buf: &mut Vec<u8>) {
        buf.reserve(<Self as SszEncode>::fixed_size() * items.len());
        let mut i = 0;
        while i < items.len() {
            items[i].ssz_append(buf);
            i += 1;
        }
    }
}

// ── SszDecode: same as Bitlist but no limit check ──

/// The bit count of an encoding of `len` bytes whose delimiter is bit `delimiter` of the last
/// byte.
///
/// A progressive bitlist has no limit, so every count that fits in a `usize` is accepted, up to
/// and including `usize::MAX`, whose `encoded_len` does not overflow either. A count past
/// `usize::MAX` is refused with `usize::MAX` as both the expected and the reported count.
fn progressive_bit_len(len: usize, delimiter: usize) -> Result<usize, DecodeError> {
    match decoded_bit_len(len, delimiter, usize::MAX) {
        Ok(bit_len) => Ok(bit_len),
        Err(got) => Err(DecodeError::InvalidByteLength {
            expected: usize::MAX,
            got,
        }),
    }
}

impl SszDecode for ProgressiveBitlist {
    fn is_fixed_size() -> bool {
        false
    }

    fn fixed_size() -> usize {
        0
    }

    fn from_ssz_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        if bytes.is_empty() {
            return Err(DecodeError::MissingDelimiterBit);
        }

        let last_byte = bytes[bytes.len() - 1];
        if last_byte == 0 {
            return Err(DecodeError::MissingDelimiterBit);
        }

        let highest_bit = 7 - last_byte.leading_zeros() as usize;
        let bit_len = progressive_bit_len(bytes.len(), highest_bit)?;

        // Copy bytes, clear the delimiter bit
        let mut data = SmallVec::from_slice(bytes);
        data[bytes.len() - 1] &= !(1 << highest_bit);

        // Trim trailing zero bytes
        let needed_bytes = bit_len.div_ceil(8);
        data.truncate(needed_bytes);

        Ok(Self {
            bytes: data,
            len: bit_len,
        })
    }

    // The trait's default method, written out here unchanged (see `ssz_append_fixed_slice`).
    fn ssz_decode_fixed_vec(bytes: &[u8]) -> Result<Vec<Self>, DecodeError> {
        let item_size = <Self as SszDecode>::fixed_size();
        assert!(item_size != 0, "chunk size must be non-zero");
        let count = bytes.len() / item_size;
        let mut result = Vec::with_capacity(count);
        let mut i = 0;
        while i < count {
            let start = i * item_size;
            result.push(Self::from_ssz_bytes(&bytes[start..start + item_size])?);
            i += 1;
        }
        Ok(result)
    }
}

// ── HashTreeRoot: progressive merkleization ──
// mix_in_length(merkleize_progressive(pack_bits(bytes, len)), len)

impl HashTreeRoot for ProgressiveBitlist {
    fn hash_tree_root(&self, hasher: &impl Sha256Hasher) -> Node {
        let length = self.len;
        let chunks = pack_bits(self.as_bytes(), length);
        let root = merkleize_progressive(hasher, &chunks);
        mix_in_length(hasher, &root, length)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::IndexError;

    #[test]
    #[should_panic(expected = "ProgressiveBitlist length overflows usize")]
    fn push_at_max_length_panics() {
        // Only the length matters: `push(false)` reads no byte past the end.
        let mut pb = ProgressiveBitlist {
            bytes: SmallVec::new(),
            len: usize::MAX,
        };
        pb.push(false);
    }

    #[test]
    fn set_returns_previous_value() {
        let mut pb = ProgressiveBitlist::with_length(8);
        assert_eq!(pb.set(0, true), Ok(false));
        assert_eq!(pb.set(0, true), Ok(true));
        assert_eq!(pb.set(0, false), Ok(true));
        assert_eq!(pb.set(0, false), Ok(false));
    }

    #[test]
    fn set_out_of_bounds_returns_error() {
        let mut pb = ProgressiveBitlist::with_length(3);
        assert_eq!(pb.set(3, true), Err(IndexError { index: 3, len: 3 }));
        assert_eq!(pb.set(100, true), Err(IndexError { index: 100, len: 3 }));
    }

    #[test]
    fn count_ones_empty() {
        let pb = ProgressiveBitlist::new();
        assert_eq!(pb.count_ones(), 0);
    }

    #[test]
    fn count_ones_mixed() {
        let mut pb = ProgressiveBitlist::with_length(5);
        pb.set(0, true).unwrap();
        pb.set(2, true).unwrap();
        pb.set(4, true).unwrap();
        assert_eq!(pb.count_ones(), 3);
    }

    #[test]
    fn count_ones_all_zeros() {
        let pb = ProgressiveBitlist::with_length(10);
        assert_eq!(pb.count_ones(), 0);
    }

    #[test]
    fn count_ones_all_ones() {
        let mut pb = ProgressiveBitlist::with_length(8);
        for i in 0..8 {
            pb.set(i, true).unwrap();
        }
        assert_eq!(pb.count_ones(), 8);
    }

    #[test]
    fn count_ones_non_byte_aligned() {
        let mut pb = ProgressiveBitlist::with_length(5);
        for i in 0..5 {
            pb.set(i, true).unwrap();
        }
        assert_eq!(pb.count_ones(), 5);
    }

    #[test]
    fn encoded_len_is_bits_plus_delimiter_in_bytes() {
        for len in 0..100usize {
            let pb = ProgressiveBitlist {
                bytes: SmallVec::new(),
                len,
            };
            assert_eq!(pb.encoded_len(), (len + 1).div_ceil(8), "len = {len}");
        }
    }

    #[test]
    fn decode_accepts_every_bit_count_that_fits_in_a_usize() {
        // `usize::MAX / 8` full bytes and the delimiter at bit 7: exactly `usize::MAX` bits.
        let len = usize::MAX / 8 + 1;
        assert_eq!(progressive_bit_len(len, 7), Ok(usize::MAX));
        // That count encodes back to the same number of bytes, without overflow.
        let pb = ProgressiveBitlist {
            bytes: SmallVec::new(),
            len: usize::MAX,
        };
        assert_eq!(pb.encoded_len(), len);
        // One more full byte holds a count past `usize::MAX`.
        assert_eq!(
            progressive_bit_len(usize::MAX / 8 + 2, 0),
            Err(DecodeError::InvalidByteLength {
                expected: usize::MAX,
                got: usize::MAX
            })
        );
    }
}
