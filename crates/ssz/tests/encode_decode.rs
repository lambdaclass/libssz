use libssz::{
    decode_vector, ContainerDecoder, ContainerEncoder, DecodeError, SszDecode, SszEncode,
};

// ── bool ──

#[test]
fn bool_true_round_trip() {
    let encoded = true.to_ssz();
    assert_eq!(encoded, vec![1]);
    assert!(bool::from_ssz_bytes(&encoded).unwrap());
}

#[test]
fn bool_false_round_trip() {
    let encoded = false.to_ssz();
    assert_eq!(encoded, vec![0]);
    assert!(!bool::from_ssz_bytes(&encoded).unwrap());
}

#[test]
fn bool_invalid_byte() {
    assert_eq!(
        bool::from_ssz_bytes(&[2]),
        Err(DecodeError::InvalidBooleanByte(2))
    );
}

#[test]
fn bool_wrong_length() {
    assert_eq!(
        bool::from_ssz_bytes(&[0, 1]),
        Err(DecodeError::InvalidFixedLength {
            expected: 1,
            got: 2
        })
    );
}

// ── u8 ──

#[test]
fn u8_round_trip() {
    for val in [0u8, 1, 127, 255] {
        let encoded = val.to_ssz();
        assert_eq!(encoded, vec![val]);
        assert_eq!(u8::from_ssz_bytes(&encoded).unwrap(), val);
    }
}

// ── u16 ──

#[test]
fn u16_round_trip() {
    let val: u16 = 0x0102;
    let encoded = val.to_ssz();
    assert_eq!(encoded, vec![0x02, 0x01]); // little-endian
    assert_eq!(u16::from_ssz_bytes(&encoded).unwrap(), val);
}

// ── u32 ──

#[test]
fn u32_round_trip() {
    let val: u32 = 0x01020304;
    let encoded = val.to_ssz();
    assert_eq!(encoded, vec![0x04, 0x03, 0x02, 0x01]);
    assert_eq!(u32::from_ssz_bytes(&encoded).unwrap(), val);
}

// ── u64 ──

#[test]
fn u64_round_trip() {
    let val: u64 = 0x0102030405060708;
    let encoded = val.to_ssz();
    assert_eq!(
        encoded,
        vec![0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]
    );
    assert_eq!(u64::from_ssz_bytes(&encoded).unwrap(), val);
}

// ── u128 ──

#[test]
fn u128_round_trip() {
    let val: u128 = 1;
    let encoded = val.to_ssz();
    assert_eq!(encoded.len(), 16);
    assert_eq!(u128::from_ssz_bytes(&encoded).unwrap(), val);
}

// ── u256 ([u8; 32]) ──

#[test]
fn u256_round_trip() {
    let mut val = [0u8; 32];
    val[0] = 1;
    val[31] = 0xFF;
    let encoded = val.to_ssz();
    assert_eq!(encoded.len(), 32);
    assert_eq!(<[u8; 32]>::from_ssz_bytes(&encoded).unwrap(), val);
}

// ── Vec<u16> (fixed-element list) ──

#[test]
fn vec_u16_round_trip() {
    let val: Vec<u16> = vec![1, 2, 3];
    let encoded = val.to_ssz();
    // 3 × 2 bytes = 6 bytes, LE
    assert_eq!(encoded, vec![0x01, 0x00, 0x02, 0x00, 0x03, 0x00]);
    assert_eq!(Vec::<u16>::from_ssz_bytes(&encoded).unwrap(), val);
}

#[test]
fn vec_empty() {
    let val: Vec<u16> = vec![];
    let encoded = val.to_ssz();
    assert_eq!(encoded, vec![]);
    assert_eq!(Vec::<u16>::from_ssz_bytes(&encoded).unwrap(), val);
}

// ── Vec<Vec<u8>> (variable-element list) ──

#[test]
fn vec_of_vecs_round_trip() {
    let val: Vec<Vec<u8>> = vec![vec![1, 2], vec![3], vec![4, 5, 6]];
    let encoded = val.to_ssz();

    // 3 offsets (4 bytes each) = 12 bytes fixed part
    // offset[0] = 12, offset[1] = 14, offset[2] = 15
    // data: [1,2], [3], [4,5,6]
    let expected = vec![
        12, 0, 0, 0, // offset to [1,2]
        14, 0, 0, 0, // offset to [3]
        15, 0, 0, 0, // offset to [4,5,6]
        1, 2, // data[0]
        3, // data[1]
        4, 5, 6, // data[2]
    ];
    assert_eq!(encoded, expected);
    assert_eq!(Vec::<Vec<u8>>::from_ssz_bytes(&encoded).unwrap(), val);
}

#[test]
fn vec_of_vecs_empty() {
    let val: Vec<Vec<u8>> = vec![];
    let encoded = val.to_ssz();
    assert!(encoded.is_empty());
    assert_eq!(Vec::<Vec<u8>>::from_ssz_bytes(&encoded).unwrap(), val);
}

// A zero first offset would imply 0 elements while the offset/scope boundary
// describes 1 element spanning the whole input; it must be rejected up front.
// See https://github.com/leanEthereum/leanSpec/issues/1175
#[test]
fn vec_of_vecs_zero_first_offset() {
    let bytes = [0x00, 0x00, 0x00, 0x00, 0xAA, 0xBB, 0xCC, 0xDD];
    assert_eq!(
        Vec::<Vec<u8>>::from_ssz_bytes(&bytes),
        Err(DecodeError::InvalidFirstOffset {
            expected: 4,
            got: 0
        })
    );

    // Same with no trailing data: only an offset table pointing at itself.
    let bytes = [0x00, 0x00, 0x00, 0x00];
    assert_eq!(
        Vec::<Vec<u8>>::from_ssz_bytes(&bytes),
        Err(DecodeError::InvalidFirstOffset {
            expected: 4,
            got: 0
        })
    );
}

// ── ContainerEncoder / ContainerDecoder ──

/// Simulates a container: { a: u32, b: Vec<u8>, c: u16 }
/// Fixed part: 4 (u32) + 4 (offset) + 2 (u16) = 10 bytes
#[test]
fn container_mixed_round_trip() {
    let a: u32 = 42;
    let b: Vec<u8> = vec![0xAA, 0xBB, 0xCC];
    let c: u16 = 1000;

    // Encode
    let mut buf = Vec::new();
    let fixed_part_len_enc = 4 + 4 + 2; // u32 + offset + u16
    let mut encoder = ContainerEncoder::new(&mut buf, fixed_part_len_enc);
    encoder.append_fixed(&a);
    encoder.append_variable(&b);
    encoder.append_fixed(&c);
    encoder.finalize();

    // Expected:
    // [42, 0, 0, 0]         a = 42 (u32 LE)
    // [10, 0, 0, 0]         offset to b's data (fixed part = 4+4+2 = 10)
    // [0xE8, 0x03]          c = 1000 (u16 LE)
    // [0xAA, 0xBB, 0xCC]    b's data
    let expected = vec![42, 0, 0, 0, 10, 0, 0, 0, 0xE8, 0x03, 0xAA, 0xBB, 0xCC];
    assert_eq!(buf, expected);

    // Decode
    let fixed_part_len = 4 + 4 + 2; // u32 + offset + u16
    let mut decoder = ContainerDecoder::new(&buf, fixed_part_len).unwrap();
    let dec_a: u32 = decoder.decode_fixed().unwrap();
    decoder.read_variable_offset().unwrap();
    let dec_c: u16 = decoder.decode_fixed().unwrap();
    let dec_b: Vec<u8> = decoder.decode_variable().unwrap();

    assert_eq!(dec_a, a);
    assert_eq!(dec_b, b);
    assert_eq!(dec_c, c);
}

/// All-fixed container: { x: u32, y: u64 }
#[test]
fn container_all_fixed_round_trip() {
    let x: u32 = 7;
    let y: u64 = 999;

    let mut buf = Vec::new();
    let mut encoder = ContainerEncoder::new(&mut buf, 4 + 8);
    encoder.append_fixed(&x);
    encoder.append_fixed(&y);
    encoder.finalize();

    assert_eq!(buf.len(), 4 + 8);

    let mut decoder = ContainerDecoder::new(&buf, 12).unwrap();
    let dec_x: u32 = decoder.decode_fixed().unwrap();
    let dec_y: u64 = decoder.decode_fixed().unwrap();
    decoder.finish_fixed().unwrap();

    assert_eq!(dec_x, x);
    assert_eq!(dec_y, y);
}

/// Container with extra bytes should fail.
#[test]
fn container_extra_bytes() {
    let mut buf = vec![0u8; 16]; // 12-byte container + 4 extra bytes
    buf[0] = 7; // x = 7

    let mut decoder = ContainerDecoder::new(&buf, 12).unwrap();
    let _x: u32 = decoder.decode_fixed().unwrap();
    let _y: u64 = decoder.decode_fixed().unwrap();
    assert!(decoder.finish_fixed().is_err());
}

// ── encoded_len ──

#[test]
fn encoded_len_matches_actual() {
    let val: Vec<Vec<u8>> = vec![vec![1, 2, 3], vec![], vec![4]];
    assert_eq!(val.encoded_len(), val.to_ssz().len());

    let fixed: Vec<u32> = vec![1, 2, 3, 4, 5];
    assert_eq!(fixed.encoded_len(), fixed.to_ssz().len());

    assert_eq!(true.encoded_len(), 1);
    assert_eq!(42u64.encoded_len(), 8);
}

// ── Error cases ──

#[test]
fn u32_wrong_length() {
    assert_eq!(
        u32::from_ssz_bytes(&[1, 2, 3]),
        Err(DecodeError::InvalidFixedLength {
            expected: 4,
            got: 3
        })
    );
}

#[test]
fn vec_u32_not_divisible() {
    // 5 bytes is not divisible by 4
    assert!(Vec::<u32>::from_ssz_bytes(&[1, 2, 3, 4, 5]).is_err());
}

// ── Byte array round trips (Ethereum-sized: pubkeys, signatures) ──

#[test]
fn byte_array_4_round_trip() {
    let val = [0x01, 0x02, 0x03, 0x04];
    let encoded = val.to_ssz();
    assert_eq!(<[u8; 4]>::from_ssz_bytes(&encoded).unwrap(), val);
}

#[test]
fn byte_array_20_round_trip() {
    // Ethereum address size
    let mut val = [0u8; 20];
    val[0] = 0xDE;
    val[19] = 0xAD;
    let encoded = val.to_ssz();
    assert_eq!(encoded.len(), 20);
    assert_eq!(<[u8; 20]>::from_ssz_bytes(&encoded).unwrap(), val);
}

#[test]
fn byte_array_48_round_trip() {
    // BLS public key size
    let mut val = [0u8; 48];
    val[0] = 0xAB;
    val[47] = 0xCD;
    let encoded = val.to_ssz();
    assert_eq!(encoded.len(), 48);
    assert_eq!(<[u8; 48]>::from_ssz_bytes(&encoded).unwrap(), val);
}

#[test]
fn byte_array_96_round_trip() {
    // BLS signature size
    let mut val = [0u8; 96];
    val[0] = 0x01;
    val[95] = 0xFF;
    let encoded = val.to_ssz();
    assert_eq!(encoded.len(), 96);
    assert_eq!(<[u8; 96]>::from_ssz_bytes(&encoded).unwrap(), val);
}

#[test]
fn byte_array_wrong_length() {
    let err = <[u8; 48]>::from_ssz_bytes(&[0u8; 32]).unwrap_err();
    assert_eq!(
        err,
        DecodeError::InvalidFixedLength {
            expected: 48,
            got: 32
        }
    );
}

// ── Variable-length decoding: malformed data from untrusted peers ──

#[test]
fn variable_list_truncated_offset_region() {
    // Only 2 bytes when we need at least 4 for the first offset
    let err = Vec::<Vec<u8>>::from_ssz_bytes(&[0x01, 0x02]).unwrap_err();
    assert_eq!(
        err,
        DecodeError::InvalidByteLength {
            expected: 4,
            got: 2
        }
    );
}

#[test]
fn variable_list_first_offset_not_aligned() {
    // First offset = 5 (not a multiple of 4) — invalid
    let bytes = 5u32.to_le_bytes();
    let err = Vec::<Vec<u8>>::from_ssz_bytes(&bytes).unwrap_err();
    assert_eq!(
        err,
        DecodeError::InvalidFirstOffset {
            expected: 0,
            got: 5
        }
    );
}

#[test]
fn variable_list_offset_out_of_bounds() {
    // Two items: first offset = 8 (correct), second offset = 255 (way past end)
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&8u32.to_le_bytes()); // offset[0] = 8
    bytes.extend_from_slice(&255u32.to_le_bytes()); // offset[1] = 255 (out of bounds)
    bytes.extend_from_slice(&[0xAA]); // some data
    let err = Vec::<Vec<u8>>::from_ssz_bytes(&bytes).unwrap_err();
    assert_eq!(
        err,
        DecodeError::OffsetOutOfBounds {
            offset: 255,
            length: 9
        }
    );
}

#[test]
fn variable_list_offsets_not_monotonic() {
    // Two items: first offset = 8, second offset = 7 (decreasing — corrupt)
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&8u32.to_le_bytes()); // offset[0] = 8
    bytes.extend_from_slice(&7u32.to_le_bytes()); // offset[1] = 7 (not monotonic)
    bytes.extend_from_slice(&[0xAA, 0xBB]); // data
    let err = Vec::<Vec<u8>>::from_ssz_bytes(&bytes).unwrap_err();
    assert_eq!(err, DecodeError::OffsetsAreNotMonotonicallyIncreasing);
}

#[test]
fn variable_list_single_empty_item() {
    // One variable-length item that is empty: offset[0] = 4, no data after offsets
    let bytes = 4u32.to_le_bytes();
    let decoded = Vec::<Vec<u8>>::from_ssz_bytes(&bytes).unwrap();
    assert_eq!(decoded, vec![Vec::<u8>::new()]);
}

// ── ContainerDecoder edge cases ──

#[test]
fn container_decoder_bytes_too_short() {
    // Fixed part expects 12 bytes, only give 8
    let bytes = [0u8; 8];
    match ContainerDecoder::new(&bytes, 12) {
        Err(DecodeError::InvalidByteLength {
            expected: 12,
            got: 8,
        }) => {}
        Err(e) => panic!("unexpected error: {e:?}"),
        Ok(_) => panic!("expected error"),
    }
}

#[test]
fn container_decoder_fixed_field_overflow() {
    // Container with just a u64 field, but only 4 bytes available
    let bytes = [0u8; 4];
    let mut decoder = ContainerDecoder::new(&bytes, 4).unwrap();
    let err = decoder.decode_fixed::<u64>().unwrap_err();
    assert_eq!(
        err,
        DecodeError::InvalidByteLength {
            expected: 8, // cursor(0) + size(8) = 8, but only 4 bytes
            got: 4
        }
    );
}

#[test]
fn container_decoder_variable_offset_out_of_bounds() {
    // Simulate a container { x: Vec<u8> } where the offset points past the buffer
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&255u32.to_le_bytes()); // offset = 255, way past end
    let mut decoder = ContainerDecoder::new(&bytes, 4).unwrap();
    let err = decoder.read_variable_offset().unwrap_err();
    // First offset (255) != fixed_part_len (4), caught before the out-of-bounds check
    assert_eq!(
        err,
        DecodeError::InvalidFirstOffset {
            expected: 4,
            got: 255
        }
    );
}

#[test]
fn container_decoder_variable_offsets_not_monotonic() {
    // Container { a: Vec<u8>, b: Vec<u8> } with offsets [8, 4] — decreasing
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&8u32.to_le_bytes()); // offset a = 8 = fixed_part_len, ok
    bytes.extend_from_slice(&4u32.to_le_bytes()); // offset b = 4 (not monotonic)
    let mut decoder = ContainerDecoder::new(&bytes, 8).unwrap();
    decoder.read_variable_offset().unwrap(); // offset a = 8 = fixed_part_len, ok
    let err = decoder.read_variable_offset().unwrap_err();
    assert_eq!(err, DecodeError::OffsetsAreNotMonotonicallyIncreasing);
}

#[test]
fn container_decoder_decode_variable_without_offsets() {
    // Try to decode a variable field without having read any offsets
    let bytes = [0u8; 8];
    let mut decoder = ContainerDecoder::new(&bytes, 8).unwrap();
    let err = decoder.decode_variable::<Vec<u8>>().unwrap_err();
    assert_eq!(
        err,
        DecodeError::InvalidByteLength {
            expected: 1,
            got: 0
        }
    );
}

// ── Error Display ──

#[test]
fn decode_error_display_formats_correctly() {
    use std::fmt::Write;

    // Verify Display impl works (used in error reporting)
    let err = DecodeError::InvalidFixedLength {
        expected: 4,
        got: 2,
    };
    let mut s = String::new();
    write!(s, "{err}").unwrap();
    assert!(s.contains("InvalidFixedLength"));
    assert!(s.contains("4"));
    assert!(s.contains("2"));

    // Verify Error trait impl
    let err_ref: &dyn std::error::Error = &err;
    assert!(err_ref.to_string().contains("InvalidFixedLength"));
}

// ── Generic byte array encode/decode (non-standard sizes) ──

#[test]
fn encode_byte_array_7() {
    let arr = [0xab_u8; 7];
    assert_eq!(arr.to_ssz(), arr.to_vec());
    assert_eq!(<[u8; 7] as SszEncode>::fixed_size(), 7);
    assert!(<[u8; 7] as SszEncode>::is_fixed_size());
}

#[test]
fn encode_byte_array_52() {
    let arr = [0xcd_u8; 52];
    assert_eq!(arr.to_ssz(), arr.to_vec());
    assert_eq!(<[u8; 52] as SszEncode>::fixed_size(), 52);
}

#[test]
fn encode_byte_array_100() {
    let arr = [0xff_u8; 100];
    assert_eq!(arr.to_ssz(), arr.to_vec());
    assert_eq!(<[u8; 100] as SszEncode>::fixed_size(), 100);
}

#[test]
fn decode_byte_array_7() {
    let bytes = [0xab_u8; 7];
    let decoded = <[u8; 7]>::from_ssz_bytes(&bytes).unwrap();
    assert_eq!(decoded, bytes);
}

#[test]
fn decode_byte_array_52() {
    let bytes = [0xcd_u8; 52];
    let decoded = <[u8; 52]>::from_ssz_bytes(&bytes).unwrap();
    assert_eq!(decoded, bytes);
}

#[test]
fn decode_byte_array_wrong_length() {
    let bytes = [0u8; 31];
    let err = <[u8; 52]>::from_ssz_bytes(&bytes).unwrap_err();
    assert_eq!(
        err,
        DecodeError::InvalidFixedLength {
            expected: 52,
            got: 31
        }
    );
}

#[test]
fn roundtrip_byte_array_33() {
    let arr = [0x42_u8; 33];
    let encoded = arr.to_ssz();
    let decoded = <[u8; 33]>::from_ssz_bytes(&encoded).unwrap();
    assert_eq!(arr, decoded);
}

// ── ContainerEncoder default ──

#[test]
fn container_encoder_new() {
    let mut buf1 = Vec::new();
    let mut buf2 = Vec::new();
    let mut enc1 = ContainerEncoder::new(&mut buf1, 4);
    enc1.append_fixed(&42u32);
    enc1.finalize();
    let mut enc2 = ContainerEncoder::new(&mut buf2, 4);
    enc2.append_fixed(&42u32);
    enc2.finalize();
    assert_eq!(buf1, buf2);
}

// ── Integer lists around the encoder's batch size ──

/// Compares the encoding of the whole list (`to_ssz` and `ssz_append`) with that of its
/// items one by one, and decodes it back.
fn check_uint_list<T>(items: Vec<T>, width: usize)
where
    T: SszEncode + SszDecode + PartialEq + core::fmt::Debug,
{
    let mut expected = Vec::new();
    for item in &items {
        item.ssz_append(&mut expected);
    }
    assert_eq!(expected.len(), width * items.len());
    assert_eq!(items.to_ssz(), expected);

    // Into a buffer with existing contents and no spare capacity.
    let mut buf = vec![0xAA, 0xBB, 0xCC];
    items.ssz_append(&mut buf);
    assert_eq!(&buf[..3], &[0xAA, 0xBB, 0xCC]);
    assert_eq!(&buf[3..], &expected[..]);

    // Into a buffer with spare capacity.
    let mut roomy = Vec::with_capacity(expected.len() + 64);
    roomy.push(0x11);
    items.ssz_append(&mut roomy);
    assert_eq!(roomy[0], 0x11);
    assert_eq!(&roomy[1..], &expected[..]);

    assert_eq!(Vec::<T>::from_ssz_bytes(&expected).unwrap(), items);
}

#[test]
fn uint_lists_around_block_size() {
    // The encoder switches from the short function to the batched one at 8192 bytes: 4096
    // `u16`, 2048 `u32`, 1024 `u64`, 512 `u128`. The lengths on each side of each threshold,
    // and of its multiples, are tested.
    let lens = [
        0usize, 1, 2, 3, 511, 512, 513, 1023, 1024, 1025, 1535, 1536, 2047, 2048, 2049, 4095, 4096,
        4097, 8191, 8192, 8193, 10_000,
    ];
    for n in lens {
        let u16s: Vec<u16> = (0..n)
            .map(|i| (i as u16).wrapping_mul(40_503).wrapping_add(7))
            .collect();
        check_uint_list(u16s, 2);
        let u32s: Vec<u32> = (0..n)
            .map(|i| (i as u32).wrapping_mul(2_654_435_761).wrapping_add(7))
            .collect();
        check_uint_list(u32s, 4);
        let u64s: Vec<u64> = (0..n)
            .map(|i| {
                (i as u64)
                    .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                    .wrapping_add(7)
            })
            .collect();
        check_uint_list(u64s, 8);
        let u128s: Vec<u128> = (0..n)
            .map(|i| {
                (i as u128)
                    .wrapping_mul(0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835)
                    .wrapping_add(7)
            })
            .collect();
        check_uint_list(u128s, 16);
    }
}

#[test]
fn uint_list_decode_rejects_partial_item() {
    // Length that is not a multiple of the item width: same error for any length.
    for n in [1usize, 7, 9, 8001] {
        assert_eq!(
            Vec::<u64>::from_ssz_bytes(&vec![0u8; n]),
            Err(DecodeError::InvalidByteLength {
                expected: 8,
                got: n
            })
        );
    }
}

#[test]
fn vector_decode_matches_list_decode_on_its_own_encoding() {
    // A vector encodes as a list of the same items.
    let items: Vec<Vec<u8>> = vec![vec![1, 2], vec![], vec![3]];
    let bytes = items.to_ssz();
    assert_eq!(decode_vector::<Vec<u8>>(&bytes, 3), Ok(items));
    let words = vec![1u64, 2, 3];
    assert_eq!(decode_vector::<u64>(&words.to_ssz(), 3), Ok(words));
}

#[test]
fn vector_decode_rejects_wrong_byte_size() {
    // 3 items of 8 bytes take 24 bytes; any other size is refused with both sizes.
    for n in [0usize, 8, 16, 23, 25, 32] {
        assert_eq!(
            decode_vector::<u64>(&vec![0u8; n], 3),
            Err(DecodeError::InvalidFixedLength {
                expected: 24,
                got: n
            })
        );
    }
}

#[test]
fn vector_decode_rejects_zero_size_items() {
    assert_eq!(
        decode_vector::<[u8; 0]>(&[], 3),
        Err(DecodeError::InvalidByteLength {
            expected: 0,
            got: 0
        })
    );
}

#[test]
fn vector_decode_rejects_an_impossible_size() {
    // Neither `usize::MAX` items of 8 bytes nor their table of 4-byte offsets fit in a `usize`,
    // so every input is refused, with `usize::MAX` as the expected size.
    assert_eq!(
        decode_vector::<u64>(&[0; 8], usize::MAX),
        Err(DecodeError::InvalidFixedLength {
            expected: usize::MAX,
            got: 8
        })
    );
    assert_eq!(
        decode_vector::<Vec<u8>>(&[0; 8], usize::MAX),
        Err(DecodeError::InvalidByteLength {
            expected: usize::MAX,
            got: 8
        })
    );
}

#[test]
fn vector_decode_of_no_items_takes_only_empty_input() {
    assert_eq!(decode_vector::<Vec<u8>>(&[], 0), Ok(vec![]));
    assert_eq!(decode_vector::<u64>(&[], 0), Ok(vec![]));
    // Items of no width are refused, except in the empty vector, whose encoding is empty.
    assert_eq!(decode_vector::<[u8; 0]>(&[], 0), Ok(vec![]));
    for (bytes, got) in [(&[4u8, 0, 0, 0][..], 4), (&[0u8; 8][..], 8)] {
        let expected = DecodeError::InvalidFixedLength { expected: 0, got };
        assert_eq!(decode_vector::<Vec<u8>>(bytes, 0), Err(expected.clone()));
        assert_eq!(decode_vector::<u64>(bytes, 0), Err(expected));
    }
}

#[test]
fn vector_decode_checks_the_offset_table() {
    // First offset 8 for 2 items, then an offset before it.
    assert_eq!(
        decode_vector::<Vec<u8>>(&[8, 0, 0, 0, 4, 0, 0, 0], 2),
        Err(DecodeError::OffsetsAreNotMonotonicallyIncreasing)
    );
    // An offset past the end.
    assert!(matches!(
        decode_vector::<Vec<u8>>(&[8, 0, 0, 0, 9, 0, 0, 0], 2),
        Err(DecodeError::OffsetOutOfBounds { .. })
    ));
}
