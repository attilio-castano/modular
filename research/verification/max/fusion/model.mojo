"""Public data of the checked MAP fragment. The request travels separately."""

from std.collections import Span
from std.pathlib import Path
from evidence import parse
from intent import MAX_COUNT

# V3 results. Only APPROVED may authorize publication.
comptime APPROVED = 1
comptime UNSUPPORTED = 2
comptime REFUSED = 3
comptime INCONCLUSIVE = 4
comptime BUDGET = 5


@fieldwise_init
struct Site(ImplicitlyCopyable):
    """Three records packed together by ordinal, without assuming identity."""

    var original: Int
    var loaded: Int
    var stored_field: Int
    var score_owner: Int
    var index_owner: Int
    var producer: Int
    var cast_load: Int
    var fused: Int
    var fused_load: Int
    var field: Int
    var forwarded: Int
    var direct_slot: Int
    var call_slot: Int


@fieldwise_init
struct Pair(Copyable, Movable):
    """Inputs, score tag, site records and ordered SSA output references."""

    var inputs: Int
    var score: Int
    var sites: List[Site]
    var before: List[Int]
    var after: List[Int]

    def domain(self, request: List[Int]) -> Int:
        """Validate signed ranges before indexing or quoting a numeral."""
        var k = len(self.sites)
        var n = len(self.before)
        if (
            self.inputs < 1
            or k < 1
            or n < k
            or len(self.after) != n
            or len(request) != n
            or (self.score != 0 and self.score != 1)
        ):
            return UNSUPPORTED
        if self.inputs > MAX_COUNT or n > MAX_COUNT:
            return BUDGET
        for j in range(n):
            if not (0 <= request[j] and request[j] < self.inputs):
                return REFUSED
            if not (
                0 <= self.before[j]
                and self.before[j] < k
                and 0 <= self.after[j]
                and self.after[j] < k
            ):
                return REFUSED
        for s in self.sites:
            for v in [s.original, s.loaded, s.fused, s.fused_load]:
                if v < 0 or v >= self.inputs:
                    return REFUSED
            for v in [s.producer, s.cast_load]:
                if v < 0 or v >= k:
                    return REFUSED
            for v in [
                s.stored_field,
                s.score_owner,
                s.index_owner,
                s.field,
                s.forwarded,
                s.direct_slot,
                s.call_slot,
            ]:
                if v != 0 and v != 1:
                    return REFUSED
        return APPROVED


def decode[o: ImmOrigin](words: Span[Int32, o]) -> Optional[Pair]:
    """Decode the signed v3 projection. No request or proof comes from it."""
    if len(words) < 4:
        return None
    var k = Int(words[1])
    var n = Int(words[2])
    if k < 1 or n < k or n > MAX_COUNT or len(words) != 4 + 13 * k + 2 * n:
        return None
    var sites = List[Site]()
    for i in range(k):
        var t = 4 + 13 * i
        sites.append(
            Site(
                Int(words[t]),
                Int(words[t + 1]),
                Int(words[t + 2]),
                Int(words[t + 3]),
                Int(words[t + 4]),
                Int(words[t + 5]),
                Int(words[t + 6]),
                Int(words[t + 7]),
                Int(words[t + 8]),
                Int(words[t + 9]),
                Int(words[t + 10]),
                Int(words[t + 11]),
                Int(words[t + 12]),
            )
        )
    var b = List[Int]()
    var a = List[Int]()
    var start = 4 + 13 * k
    for j in range(n):
        b.append(Int(words[start + j]))
        a.append(Int(words[start + n + j]))
    return Pair(Int(words[0]), Int(words[3]), sites^, b^, a^)


def graph(path: String) raises -> Pair:
    """Read a typed projection supplied independently of any evidence."""
    var w = parse(Path(path).read_text(), 4 + 15 * MAX_COUNT)
    var pair = decode(Span(w))
    if not pair:
        raise Error("unsupported projected graph")
    return pair.take()
