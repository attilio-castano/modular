"""An exact finite observation experiment, including the scalar reduction.

The checker is asked about the fold over the supplied rows, without being
told which values win. All scores here are small natural numbers.
"""

from std.collections import Array
from syntax import CASE, REC, SUCC, Terms

comptime Row = Array[Int32, 16]
comptime Corpus = Array[Row, 8]


def inputs(minimum: Bool = False) -> Corpus:
    """Two tensors, four rows each. Use 23 - value for the dual experiment."""
    var rows = Corpus(fill=Row(fill=0))
    for t in range(8):
        rows[t][t] = Int32(8 + t)
        if minimum:
            for j in range(16):
                rows[t][j] = 23 - rows[t][j]
    return rows^


def select(row: Row, minimum: Bool = False) -> Tuple[Int32, Int32]:
    """Executable reference. Strict improvement retains the first index."""
    var index = 0
    for i in range(1, 16):
        if row[i] < row[index] if minimum else row[i] > row[index]:
            index = i
    return row[index], Int32(index)


def _fold(mut g: Terms, values: List[Int], minimum: Bool) -> Tuple[Int, Int]:
    # In Nat, a > b iff b applications of predecessor to a leave a successor.
    var k = g.n()
    var pred = g.lams([k, g.n()], k)
    var m = g.n()
    var previous = g.n()
    var step = g.lams([m, previous], g.add(REC, previous, g.zero(), pred))
    var score = values[0]
    var index = g.zero()
    var column = g.zero()
    for j in range(1, 16):
        column = g.add(SUCC, column)
        var a = score if minimum else values[j]
        var b = values[j] if minimum else score
        var improvement = g.add(REC, b, a, step)
        score = g.add(CASE, improvement, score, values[j])
        index = g.add(CASE, improvement, index, column)
    return score, index


def _member(mut g: Terms, rows: List[List[Int]]) -> Int:
    # Church membership. Any predicate true of all 16 computed points
    # must be true at the selected (source, row, field, value).
    var x: List[Int] = [g.n(), g.n(), g.n(), g.n()]
    var pred = g.variable(g.pis([g.n(), g.n(), g.n(), g.n()], g.prop()))
    var binders: List[Int] = [pred]
    for point in rows:
        binders.append(g.variable(g.apps(pred, point)))
    return g.lams(x, g.pis(binders, g.apps(pred, x)))


def required(rows: Corpus, minimum: Bool = False) -> Terms:
    """Equal results of these two fixed routes imply equal observations."""
    var g = Terms()
    var numbers: List[Int] = [g.zero()]
    for i in range(23):
        numbers.append(g.add(SUCC, numbers[i]))
    var points = List[List[Int]]()
    for t in range(8):
        var values = List[Int]()
        for cell in rows[t]:
            if cell < 0 or cell > 23:
                return Terms()
            values.append(numbers[Int(cell)])
        var answer = _fold(g, values, minimum)
        for f in range(2):
            points.append(
                [
                    numbers[t // 4],
                    numbers[t % 4],
                    numbers[f],
                    answer[0] if f == 0 else answer[1],
                ]
            )
    var member = _member(g, points)
    var v = g.variable(g.pis([g.n(), g.n(), g.n()], g.nat()))
    var x: List[Int] = [g.n(), g.n(), g.n(), g.n()]
    var y: List[Int] = [g.n(), g.n(), g.n(), g.n()]
    var assumptions: List[Int] = [
        g.variable(g.apps(member, x)),
        g.variable(g.apps(member, y)),
        g.variable(g.eq(x[3], y[3])),
    ]
    var a = g.apps(v, [x[0], x[1], x[2]])
    var b = g.apps(v, [y[0], y[1], y[2]])
    g.roots.append(g.pi(v, g.pis(x, g.pis(y, g.pis(assumptions, g.eq(a, b))))))
    return g^
