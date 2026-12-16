//! The 26 rows of the EIP-8526 SHAKE256/320 test cases (vectors A to G of the draft,
//! ethereum/EIPs#12937 at 2a471bd).
//!
//! A row gives the node at a generalized index of a value's tree. Each is checked twice: computed
//! as the row says, and through the branch of that index, which must rebuild the root.

#![cfg(feature = "eip8526")]

use libssz_merkle::merkle8526::{
    chunk_count_bits_40, compute_merkle_multiproof_40, compute_merkle_proof_40, length_word_40,
    list_root_40, merkleize_40, merkleize_bits_40, merkleize_bytes_40, mix_in_length_40,
    pack_basic_40, pack_bits_40, pack_bytes_40, shake256_pair_40, vector_root_40,
    verify_merkle_multiproof_40, verify_merkle_proof_40, HashTreeRoot40, Merkle40Error, Node40,
    ZERO_NODE_40,
};

fn hex40(s: &str) -> Node40 {
    let mut out = [0u8; 40];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

fn h(l: &Node40, r: &Node40) -> Node40 {
    shake256_pair_40(l, r)
}

/// Checks a row: the node computed as the row says, and its branch in `chunks`' tree.
fn row(
    chunks: &[Node40],
    limit: Option<usize>,
    root: &Node40,
    index: u64,
    node: Node40,
    hex: &str,
) {
    assert_eq!(node, hex40(hex), "gindex {index}");
    let branch = compute_merkle_proof_40(chunks, limit, index).unwrap();
    assert_eq!(
        verify_merkle_proof_40(&node, &branch, index, root),
        Ok(true),
        "gindex {index}"
    );
}

#[test]
fn vector_a_uint64_6() {
    let values = [1u64, 2, 3, 4, 5, 6];
    let chunks = pack_basic_40(&values).unwrap();
    let root = vector_root_40(&values).unwrap();
    // gindex 2: chunk_0, five values.
    row(
        &chunks,
        None,
        &root,
        2,
        chunks[0],
        "01000000000000000200000000000000030000000000000004000000000000000500000000000000",
    );
    // gindex 3: chunk_1, the sixth value and 32 zero bytes.
    row(
        &chunks,
        None,
        &root,
        3,
        chunks[1],
        "06000000000000000000000000000000000000000000000000000000000000000000000000000000",
    );
    // gindex 1: the root.
    row(
        &chunks,
        None,
        &root,
        1,
        h(&chunks[0], &chunks[1]),
        "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf",
    );
    assert_eq!(merkleize_40(&chunks, None), Ok(root));
    assert_eq!(chunks.len(), 2);
}

#[test]
fn vector_b_uint128_5() {
    let values = [1u128, 2, 3, 4, 5];
    let chunks = pack_basic_40(&values).unwrap();
    let root = vector_root_40(&values).unwrap();
    row(
        &chunks,
        None,
        &root,
        4,
        chunks[0],
        "01000000000000000000000000000000020000000000000000000000000000000000000000000000",
    );
    row(
        &chunks,
        None,
        &root,
        5,
        chunks[1],
        "03000000000000000000000000000000040000000000000000000000000000000000000000000000",
    );
    row(
        &chunks,
        None,
        &root,
        6,
        chunks[2],
        "05000000000000000000000000000000000000000000000000000000000000000000000000000000",
    );
    let left = h(&chunks[0], &chunks[1]);
    let right = h(&chunks[2], &ZERO_NODE_40);
    row(
        &chunks,
        None,
        &root,
        2,
        left,
        "60db0ac6a32324a255268ade9b31709f6bcd38d7503e7309c88c50b34cbdeab67a1a3c838161c018",
    );
    row(
        &chunks,
        None,
        &root,
        3,
        right,
        "a58d71c48309f90ac937faf3d1092a2b9d9ce3f010bddd10d65d3df5156fc7baa2f4fc36f00e707b",
    );
    row(
        &chunks,
        None,
        &root,
        1,
        h(&left, &right),
        "4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd",
    );
    assert_eq!(
        compute_merkle_proof_40(&chunks, None, 4),
        Ok(vec![chunks[1], right])
    );
    assert_eq!(
        compute_merkle_proof_40(&chunks, None, 6),
        Ok(vec![ZERO_NODE_40, left])
    );
    // A multiproof of chunks 0 and 2, which the Python tests of EthLib also check.
    let proof = compute_merkle_multiproof_40(&chunks, None, &[4, 6]).unwrap();
    assert_eq!(proof, vec![ZERO_NODE_40, chunks[1]]);
    assert_eq!(
        verify_merkle_multiproof_40(&[chunks[0], chunks[2]], &proof, &[4, 6], &root),
        Ok(true)
    );
}

#[test]
fn vector_c_bitvector_577() {
    let mut bits = [0u8; 73];
    for i in [0usize, 256, 320] {
        bits[i / 8] |= 1 << (i % 8);
    }
    let chunks = pack_bits_40(&bits, 577).unwrap();
    let root = merkleize_bits_40(&bits, 577, Some(chunk_count_bits_40(577))).unwrap();
    row(
        &chunks,
        None,
        &root,
        2,
        chunks[0],
        "01000000000000000000000000000000000000000000000000000000000000000100000000000000",
    );
    row(
        &chunks,
        None,
        &root,
        3,
        chunks[1],
        "01000000000000000000000000000000000000000000000000000000000000000000000000000000",
    );
    row(
        &chunks,
        None,
        &root,
        1,
        h(&chunks[0], &chunks[1]),
        "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919",
    );
}

/// The roots of `List[ByteVector[80], 4]` holding `items`, and the tree of its data root.
fn list_d(items: &[[u8; 80]]) -> (Vec<Node40>, Node40, Node40) {
    let elements: Vec<Node40> = items
        .iter()
        .map(|item| merkleize_bytes_40(item, Some(2)).unwrap())
        .collect();
    let data_root = merkleize_40(&elements, Some(4)).unwrap();
    (
        elements.clone(),
        data_root,
        mix_in_length_40(&data_root, items.len()),
    )
}

#[test]
fn vector_d_list_bytevector_80() {
    let mut item = [0u8; 80];
    for (i, byte) in item.iter_mut().enumerate() {
        *byte = i as u8;
    }
    let (elements, data_root, root) = list_d(&[item]);
    let len = length_word_40(1);
    // In the list's tree, the data root is the node 2 and the length the node 3: a node `g` of
    // the data tree is the node `2^depth(g) + g` of the list's tree, its branch followed by the
    // length.
    let full = |index: u64, node: Node40, hex: &str| {
        let depth = 63 - index.leading_zeros();
        let mut branch = compute_merkle_proof_40(&elements, Some(4), index).unwrap();
        branch.push(len);
        let full_index = (1u64 << (depth + 1)) | (index - (1u64 << depth));
        assert_eq!(node, hex40(hex), "gindex {full_index}");
        assert_eq!(
            verify_merkle_proof_40(&node, &branch, full_index, &root),
            Ok(true)
        );
    };
    // gindex 8: the root of the element, `SHAKE256(bytes(range(80)))`.
    let element = shake256_pair_40(
        item[..40].try_into().unwrap(),
        item[40..].try_into().unwrap(),
    );
    assert_eq!(elements[0], element);
    full(
        4,
        element,
        "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9",
    );
    // gindex 4 and 5.
    let node_4 = h(&element, &ZERO_NODE_40);
    let node_5 = h(&ZERO_NODE_40, &ZERO_NODE_40);
    full(
        2,
        node_4,
        "f652ab994c9707224ffec7020c9e36c0045e0df76907bbafe60a1602759044128fa916a05fbbed0b",
    );
    full(
        3,
        node_5,
        "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399",
    );
    // gindex 2: the data root; gindex 1: the root, with the length mixed in.
    assert_eq!(data_root, h(&node_4, &node_5));
    full(
        1,
        data_root,
        "eed27b52faed7a274e6499f63a0f641376832ebfdf7e85edde0c591fc28336d9b553aae9f2be4022",
    );
    assert_eq!(
        root,
        hex40("e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f")
    );
    assert_eq!(verify_merkle_proof_40(&root, &[], 1, &root), Ok(true));
    // The branch of gindex 8, as the Python tests of EthLib give it.
    let mut branch = compute_merkle_proof_40(&elements, Some(4), 4).unwrap();
    branch.push(len);
    assert_eq!(branch, vec![ZERO_NODE_40, node_5, len]);

    // D([]): the data root of four zero chunks, and the length 0.
    let (_, data_root, root) = list_d(&[]);
    assert_eq!(
        data_root,
        hex40("4b60482917ba589454090488e0b7246f1b559a69449c96b77fb7fec6159b17b5c4a785d238c5d69a")
    );
    assert_eq!(data_root, h(&node_5, &node_5));
    assert_eq!(
        root,
        hex40("5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749")
    );
    assert_eq!(
        verify_merkle_proof_40(&data_root, &[length_word_40(0)], 2, &root),
        Ok(true)
    );
}

#[test]
fn vector_e_container() {
    // A container of one `uint64`: one chunk, which is the root.
    let x = 1u64.hash_tree_root_40().unwrap();
    let root = merkleize_40(&[x], None).unwrap();
    assert_eq!(
        root,
        hex40("01000000000000000000000000000000000000000000000000000000000000000000000000000000")
    );
    // The depth-0 branch, and the multiproof of the root alone.
    assert_eq!(compute_merkle_proof_40(&[x], None, 1), Ok(vec![]));
    assert_eq!(verify_merkle_proof_40(&root, &[], 1, &root), Ok(true));
    assert_eq!(compute_merkle_multiproof_40(&[x], None, &[1]), Ok(vec![]));
    assert_eq!(
        verify_merkle_multiproof_40(&[root], &[], &[1], &root),
        Ok(true)
    );
}

#[test]
fn vector_f_list_uint64_9() {
    let values = [1u64, 2, 3, 4, 5, 6];
    // 9 values are two chunks: the data tree has two leaves.
    let chunks = pack_basic_40(&values).unwrap();
    let data_root = merkleize_40(&chunks, Some(2)).unwrap();
    let root = list_root_40(&values, 9).unwrap();
    let len = length_word_40(6);
    let full = |index: u64, node: Node40, hex: &str| {
        let mut branch = compute_merkle_proof_40(&chunks, Some(2), index).unwrap();
        branch.push(len);
        assert_eq!(node, hex40(hex));
        let depth = 63 - index.leading_zeros();
        let full_index = (1u64 << (depth + 1)) | (index - (1u64 << depth));
        assert_eq!(
            verify_merkle_proof_40(&node, &branch, full_index, &root),
            Ok(true)
        );
    };
    full(
        2,
        chunks[0],
        "01000000000000000200000000000000030000000000000004000000000000000500000000000000",
    );
    full(
        3,
        chunks[1],
        "06000000000000000000000000000000000000000000000000000000000000000000000000000000",
    );
    assert_eq!(data_root, h(&chunks[0], &chunks[1]));
    full(
        1,
        data_root,
        "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf",
    );
    assert_eq!(
        root,
        hex40("3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930")
    );
    assert_eq!(
        verify_merkle_proof_40(&data_root, &[len], 2, &root),
        Ok(true)
    );
    // A list over its limit has no root.
    assert_eq!(
        list_root_40(&[0u64; 10], 9),
        Err(Merkle40Error::LengthExceedsLimit)
    );
}

#[test]
fn vector_g_basic_uint64() {
    // With SHAKE256/320, the root of a basic value is its serialization padded to 40 bytes.
    assert_eq!(
        1u64.hash_tree_root_40(),
        Ok(hex40(
            "01000000000000000000000000000000000000000000000000000000000000000000000000000000"
        ))
    );
    // With SHA-256, the default, it is padded to 32 bytes.
    #[cfg(feature = "sha2-backend")]
    {
        use libssz_merkle::{HashTreeRoot, Sha2Hasher};
        let mut expected = [0u8; 32];
        expected[0] = 1;
        assert_eq!(1u64.hash_tree_root(&Sha2Hasher), expected);
    }
}

#[test]
fn byte_chunks_and_bits() {
    // X12 and X13: a 40-byte vector is its own root; a 41-byte one is two chunks.
    let b40: Vec<u8> = (0..40).collect();
    assert_eq!(
        merkleize_bytes_40(&b40, Some(1)),
        Ok(b40[..].try_into().unwrap())
    );
    let b41: Vec<u8> = (0..41).collect();
    let chunks = pack_bytes_40(&b41).unwrap();
    assert_eq!(
        merkleize_bytes_40(&b41, Some(2)),
        Ok(h(&chunks[0], &chunks[1]))
    );
}
