"""Compare the pinned production methods with the independent scalar reference."""

from std.testing import assert_equal
from std.utils.numerics import min_finite, max_finite
from monoids import ArgMax, ArgMin
import calibration


def _compare[
    minimum: Bool, index: DType, width: Int
](row: calibration.Row, score: Int32, winner: Int32) raises:
    comptime Fold = ArgMin[.int32, index, width] if minimum else ArgMax[
        .int32, index, width
    ]
    comptime ScalarFold = Fold.Single
    var scan = Fold()
    var reversed_tiles = ScalarFold()
    for tile in range(16 // width):
        var values = SIMD[.int32, width](0)
        var indices = SIMD[.int64, width](0)
        comptime for lane in range(width):
            var i = width * tile + lane
            values[lane] = row[i]
            indices[lane] = Int64(i)
        scan.accumulate[.int32, width](values, indices)
        # Reduce each tile in isolation. Join the newer tile on the left.
        var partial = Fold()
        partial.accumulate[.int32, width](values, indices)
        var newest = partial.reduce()
        newest.join(reversed_tiles)
        reversed_tiles = newest
    for result in [scan.reduce(), reversed_tiles]:
        comptime if minimum:
            var small = rebind[ArgMin[.int32, index, 1]](result)
            assert_equal(small.acc_values[0], score)
            assert_equal(small.acc_indices[0].cast[.int64](), Int64(winner))
        else:
            var large = rebind[ArgMax[.int32, index, 1]](result)
            assert_equal(large.acc_values[0], score)
            assert_equal(large.acc_indices[0].cast[.int64](), Int64(winner))


def _all_widths[minimum: Bool](row: calibration.Row) raises:
    var pair = calibration.select(row, minimum)
    comptime for shift in range(5):
        _compare[minimum, .int32, 1 << shift](row, pair[0], pair[1])
        _compare[minimum, .int64, 1 << shift](row, pair[0], pair[1])


def main() raises:
    for row in calibration.inputs(False):
        _all_widths[False](row)
    for row in calibration.inputs(True):
        _all_widths[True](row)
    # Every 16-bit mask gives one finite pattern of minimum/maximum i32
    # scores. This includes all ties and both identity-only rows.
    for mask in range(1 << 16):
        var row = calibration.Row(fill=min_finite[DType.int32]())
        for j in range(16):
            if (mask >> j) & 1:
                row[j] = max_finite[DType.int32]()
        _all_widths[False](row)
        _all_widths[True](row)
    print(
        "PASS 8 calibration rows and all 65536 extreme-value masks per"
        " operator, two schedules, five SIMD widths, i32 and i64 indices"
    )
