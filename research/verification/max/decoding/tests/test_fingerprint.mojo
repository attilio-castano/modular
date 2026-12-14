"""Check empty, short, two-block padding and long template hashes."""

from std.testing import assert_equal
from fingerprint import sha256


def _vector(value: List[UInt32], expected: List[UInt32]) raises:
    assert_equal(value, expected)


def run() raises:
    _vector(
        sha256(""),
        [
            0xE3B0C442,
            0x98FC1C14,
            0x9AFBF4C8,
            0x996FB924,
            0x27AE41E4,
            0x649B934C,
            0xA495991B,
            0x7852B855,
        ],
    )
    _vector(
        sha256("abc"),
        [
            0xBA7816BF,
            0x8F01CFEA,
            0x414140DE,
            0x5DAE2223,
            0xB00361A3,
            0x96177A9C,
            0xB410FF61,
            0xF20015AD,
        ],
    )
    _vector(
        sha256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        [
            0x248D6A61,
            0xD20638B8,
            0xE5C02693,
            0x0C3E6039,
            0xA33CE459,
            0x64FF2167,
            0xF6ECEDD4,
            0x19DB06C1,
        ],
    )
    _vector(
        sha256(String("a") * 1_000_000),
        [
            0xCDC76E5C,
            0x9914FB92,
            0x81A1C7E2,
            0x84D73E67,
            0xF1809A48,
            0xA497200E,
            0x046D39CC,
            0xC7112CD0,
        ],
    )
    print("PASS SHA-256 empty, short, padding and million-byte vectors")


def main() raises:
    run()
