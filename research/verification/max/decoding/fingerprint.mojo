"""Small SHA-256 implementation for matching known pre-JIT templates.

This is a change detector for public compiler output. It does not attest
the origin of that output. All operations on the state are modulo 2^32.
"""

from std.bit import rotate_bits_right as rot
from std.collections import Array


def sha256(text: String) -> List[UInt32]:
    """Return the eight SHA-256 words in transmission order."""
    var k: Array[UInt32, 64] = [
        0x428A2F98,
        0x71374491,
        0xB5C0FBCF,
        0xE9B5DBA5,
        0x3956C25B,
        0x59F111F1,
        0x923F82A4,
        0xAB1C5ED5,
        0xD807AA98,
        0x12835B01,
        0x243185BE,
        0x550C7DC3,
        0x72BE5D74,
        0x80DEB1FE,
        0x9BDC06A7,
        0xC19BF174,
        0xE49B69C1,
        0xEFBE4786,
        0x0FC19DC6,
        0x240CA1CC,
        0x2DE92C6F,
        0x4A7484AA,
        0x5CB0A9DC,
        0x76F988DA,
        0x983E5152,
        0xA831C66D,
        0xB00327C8,
        0xBF597FC7,
        0xC6E00BF3,
        0xD5A79147,
        0x06CA6351,
        0x14292967,
        0x27B70A85,
        0x2E1B2138,
        0x4D2C6DFC,
        0x53380D13,
        0x650A7354,
        0x766A0ABB,
        0x81C2C92E,
        0x92722C85,
        0xA2BFE8A1,
        0xA81A664B,
        0xC24B8B70,
        0xC76C51A3,
        0xD192E819,
        0xD6990624,
        0xF40E3585,
        0x106AA070,
        0x19A4C116,
        0x1E376C08,
        0x2748774C,
        0x34B0BCB5,
        0x391C0CB3,
        0x4ED8AA4A,
        0x5B9CCA4F,
        0x682E6FF3,
        0x748F82EE,
        0x78A5636F,
        0x84C87814,
        0x8CC70208,
        0x90BEFFFA,
        0xA4506CEB,
        0xBEF9A3F7,
        0xC67178F2,
    ]
    var state: List[UInt32] = [
        0x6A09E667,
        0xBB67AE85,
        0x3C6EF372,
        0xA54FF53A,
        0x510E527F,
        0x9B05688C,
        0x1F83D9AB,
        0x5BE0CD19,
    ]
    var buf = text.as_bytes()
    var count = len(buf)
    var size = ((count + 72) // 64) * 64
    var bits = UInt64(count) * 8
    var w = Array[UInt32, 64](fill=0)
    for base in range(0, size, 64):
        for i in range(16):
            var word = UInt32(0)
            for j in range(4):
                var pos = base + 4 * i + j
                var byte = UInt32(0)
                if pos < count:
                    byte = UInt32(buf[pos])
                elif pos == count:
                    byte = 128
                elif pos >= size - 8:
                    byte = UInt32((bits >> UInt64(8 * (size - pos - 1))) & 255)
                word = (word << 8) | byte
            w[i] = word
        for i in range(16, 64):
            var x = w[i - 15]
            var y = w[i - 2]
            var s0 = rot[7](x) ^ rot[18](x) ^ (x >> 3)
            var s1 = rot[17](y) ^ rot[19](y) ^ (y >> 10)
            w[i] = w[i - 16] + s0 + w[i - 7] + s1
        var a = state[0]
        var b = state[1]
        var c = state[2]
        var d = state[3]
        var e = state[4]
        var f = state[5]
        var g = state[6]
        var h = state[7]
        for i in range(64):
            var ch = (e & f) ^ ((~e) & g)
            var maj = (a & b) ^ (a & c) ^ (b & c)
            var first = (
                h + (rot[6](e) ^ rot[11](e) ^ rot[25](e)) + ch + k[i] + w[i]
            )
            var second = (rot[2](a) ^ rot[13](a) ^ rot[22](a)) + maj
            h = g
            g = f
            f = e
            e = d + first
            d = c
            c = b
            b = a
            a = first + second
        state[0] += a
        state[1] += b
        state[2] += c
        state[3] += d
        state[4] += e
        state[5] += f
        state[6] += g
        state[7] += h
    return state^
