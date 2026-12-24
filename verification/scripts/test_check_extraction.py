import unittest

from check_extraction import mask


class Mask(unittest.TestCase):
    def test_line_numbers_are_ignored(self):
        self.assertEqual(mask("Source: 'src/avx2.rs', lines 1:0-2:1 -/"),
                         mask("Source: 'src/avx2.rs', lines 30:4-31:10 -/"))

    def test_the_build_hash_is_ignored(self):
        path = "Source: '{}/build/libssz-merkle{}0123456789abcdef/out/zero_hashes.rs'"
        self.assertEqual(mask(path.format("target/debug", "/")),
                         mask(path.format("/home/ci/target/debug", "/")
                              .replace("0123456789abcdef", "fedcba9876543210")))

    def test_the_versions_of_the_dependencies_are_ignored(self):
        path = "'/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/{}/src/uint.rs'"
        self.assertEqual(mask(path.format("uint-0.10.0")), mask(path.format("uint-0.10.2")))
        self.assertNotEqual(mask(path.format("uint-0.10.0")),
                            mask(path.format("primitive-types-0.10.0")))

    def test_the_rest_is_not(self):
        for old, new in [("Source: 'src/avx2.rs'", "Source: 'src/avx512.rs'"),
                         ("avx2.rotate 2#i32 30#i32 x", "avx2.rotate 3#i32 29#i32 x")]:
            self.assertNotEqual(mask(old), mask(new))


if __name__ == "__main__":
    unittest.main()
