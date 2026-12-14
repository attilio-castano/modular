"""Typed observations of one dynamic mask in two complete driver programs."""

from syntax import Terms, CASE
from logic import falsehood, le, lt, remaining, succ
import effects

comptime MAX_WORDS = 13 + 2 * effects.WORDS


@fieldwise_init
struct Project(Copyable, Movable):
    """The variable fields of the v6 driver record. Both sources are slot 0."""

    var sentinel: Int
    var index: Int
    var start: Int
    var default: Int
    var origin: Int
    var post: List[Int]

    def materialize(self, mut t: Terms, m: Int) -> Int:
        """A shift by one is a deliberate negative control."""
        var i = t.n()
        var j = i if self.origin == 0 else succ(t, i)
        return t.lam(i, t.app(m, j))

    def initial(self, mut t: Terms, n: Int) -> Int:
        return n if self.default else t.zero()


def _read(words: List[Int32], at: Int, n: Int, limit: Int) raises -> List[Int]:
    var result = List[Int]()
    for i in range(at, at + n):
        var x = Int(words[i])
        if x < 0 or x > limit:
            raise Error("out of domain")
        result.append(x)
    return result^


def decode(words: List[Int32], request: List[Int]) raises -> Project:
    """Require two symbolic dimensions, one site and a single requested mask."""
    if len(words) != MAX_WORDS or words[0] != 6:
        raise Error("expected a complete driver projection")
    if words[1] != 0 or words[2] != 0 or words[3] != 1:
        raise Error("unreviewed dynamic ABI")
    if len(request) != 1 or request[0] != 0:
        raise Error("unknown requested mask")
    var flags = _read(words, 4, 4, 1)
    # Each side must load slot zero and return the only dispatch.
    _ = _read(words, 8, 4, 0)
    var origin = _read(words, 12, 1, 1)
    var post = _read(words, 13, 2 * effects.WORDS, 16)
    effects.validate(post)
    return Project(flags[0], flags[1], flags[2], flags[3], origin[0], post^)


def numeral(mut t: Terms, x: Int) -> Int:
    var value = t.zero()
    for _ in range(x):
        value = succ(t, value)
    return value


def bank(mut t: Terms) -> Int:
    """An arbitrary input, row, column to natural function."""
    return t.variable(t.pis([t.n(), t.n(), t.n()], t.nat()))


def score(mut t: Terms, g: Project, n: Int, m: Int, i: Int) -> Int:
    """Range starts at n + 1 with step -1. Append the observed sentinel."""
    var left = remaining(t, n, i)
    var bit = t.add(CASE, left, numeral(t, g.sentinel), t.app(m, i))
    return t.add(CASE, bit, t.zero(), remaining(t, succ(t, n), i))


def best(mut t: Terms, g: Project, n: Int, m: Int, k: Int) -> Int:
    """This score, independently of the mathematical descending weights."""
    var i = t.n()
    var bigger = lt(t, score(t, g, n, m, k), score(t, g, n, m, i))
    var valid = t.variable(le(t, i, n))
    return t.pis([i, valid, t.variable(bigger)], falsehood(t))
