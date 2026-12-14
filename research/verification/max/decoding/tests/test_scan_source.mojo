"""Calibrate the production scan loop and ArgMax methods on CPU data."""

from std.testing import assert_equal
from std.sys import argv
from monoids import ArgMax


@fieldwise_init
struct Rejections:
    var row: Int
    var width: Int
    var bits: Int
    var calls: Int

    def bit(self, i: Int) -> Bool:
        if i < 60:
            return Bool((self.bits >> i) & 1)
        # Also exercise the final column of very wide rows.
        return i == self.width - 1 and self.bits == 1 << 60

    def load[width: Int](mut self, idx: Tuple[Int, Int]) raises -> Bool:
        comptime assert width == 1
        assert_equal(idx[0], self.row)
        assert_equal(idx[1], self.calls)
        if self.calls >= self.width:
            raise Error("out of row")
        self.calls += 1
        return self.bit(idx[1])


@fieldwise_init
struct Output:
    var row: Int
    var value: Int64

    def store(mut self, idx: Tuple[Int, Int], x: Int64) raises:
        assert_equal(idx[0], self.row)
        assert_equal(idx[1], 0)
        assert_equal(self.value, Int64(-1))
        self.value = x


def scan(row: Int, num_steps: Int, bits: Int) raises -> Int:
    var rejected = Rejections(row, num_steps, bits, 0)
    var dst = Output(row, -1)
    # INSERT_REVIEWED_LOOP
    var k = Int(dst.value)
    assert_equal(rejected.calls, min(num_steps, k + 1))
    return k


def coefficient(mask: Rejections, i: Int) -> Int64:
    # Reproduce the emitted -1 bool literal and both widening casts.
    var bit = SIMD[DType.bool, 1](-1) if i == mask.width else SIMD[
        DType.bool, 1
    ](mask.bit(i))
    return bit.cast[.int32]().cast[.int64]() * Int64(mask.width + 1 - i)


def argmax[index: DType](mask: Rejections) -> Int:
    var acc = ArgMax[.int64, index, 1]()
    for i in range(mask.width + 1):
        acc.accumulate[.int64, 1](coefficient(mask, i), Int64(i))
    return Int(acc.acc_indices[0])


def tiled[index: DType, width: Int](mask: Rejections, expected: Int) raises:
    """Eight columns. Vary grouping, arrival order and duplicate visits."""
    comptime Fold = ArgMax[.int64, index, width]
    var forward = Fold()
    var reversed_tiles = Fold.Single()
    var duplicated = Fold()
    var permuted = Fold()
    for tile in range(8 // width):
        var values = SIMD[.int64, width](0)
        var indices = SIMD[.int64, width](0)
        var perm_values = SIMD[.int64, width](0)
        var perm_indices = SIMD[.int64, width](0)
        comptime for lane in range(width):
            var i = tile * width + lane
            indices[lane] = Int64(i)
            values[lane] = coefficient(mask, i)
            var j = (3 * i + 5) % 8
            perm_indices[lane] = Int64(j)
            perm_values[lane] = coefficient(mask, j)
        forward.accumulate[.int64, width](values, indices)
        permuted.accumulate[.int64, width](perm_values, perm_indices)
        var partial = Fold()
        partial.accumulate[.int64, width](values, indices)
        var newer = partial.reduce()
        newer.join(reversed_tiles)
        reversed_tiles = newer
        duplicated.join(partial)
        duplicated.join(partial)
    for result in [
        forward.reduce(),
        reversed_tiles,
        duplicated.reduce(),
        permuted.reduce(),
    ]:
        var scalar = rebind[ArgMax[.int64, index, 1]](result)
        assert_equal(scalar.acc_indices[0].cast[.int64](), Int64(expected))
        assert_equal(scalar.acc_values[0], Int64(8 - expected))


def compare(row: Int, n: Int, bits: Int) raises -> Int:
    var mask = Rejections(row, n, bits, 0)
    var expected = n
    for i in range(n):
        if mask.bit(i):
            expected = min(expected, i)
    var k = scan(row, n, bits)
    assert_equal(k, expected)
    assert_equal(argmax[.int32](mask), expected)
    assert_equal(argmax[.int64](mask), expected)
    if n == 7:
        comptime for shift in range(4):
            tiled[.int32, 1 << shift](mask, expected)
            tiled[.int64, 1 << shift](mask, expected)
    return k


def main() raises:
    var args = argv()
    if len(args) == 2:
        var n = Int(args[1])
        if n < 0 or n > 16:
            raise Error("expected a width from 0 to 16")
        for bits in range(1 << n):
            print(compare(bits, n, bits))
        return
    var rows = 0
    for n in range(17):
        for bits in range(1 << n):
            _ = compare(rows, n, bits)
            rows += 1
    for n in [31, 32, 33, 63, 64, 65, 128, 129, 4095, 4096, 4097]:
        for bits in [0, 1, 2, 34, 1 << 30, 1 << 60]:
            _ = compare(rows, n, bits)
            rows += 1
    print("PASS 128 scored rows, 4 schedules, 4 SIMD widths, 2 index widths")
    print("PASS scan loop, loads, store, ArgMax i32 and i64 on", rows, "rows")
