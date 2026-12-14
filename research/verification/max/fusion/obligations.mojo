"""Construct closed propositions from the projection and the caller alone."""

from model import Pair, APPROVED
from syntax import Terms, SUCC, CASE


def _at(mut g: Terms, entries: List[Int], ordinal: Int) -> Int:
    # Quote a bounded ordinal low bit first. At each level the kernel
    # selects every even or every odd entry. Keep the last unpaired
    # entry. Bounds make its missing sibling unreachable.
    var level = entries.copy()
    var size = len(level)
    var index = ordinal
    while size > 1:
        var bit = g.one() if index & 1 else g.zero()
        for j in range(size // 2):
            level[j] = g.add(CASE, bit, level[2 * j], level[2 * j + 1])
        if size & 1:
            level[size // 2] = level[size - 1]
        size = (size + 1) // 2
        index = index >> 1
    return level[0]


def _observe(mut g: Terms, source: Int, field: Int, expected: Int):
    # Both routes are at the verified row coordinate. Quantify over that
    # row and the entire interpretation, including the common widening.
    var row = g.n()
    var v = g.variable(g.pis([g.n(), g.n(), g.n()], g.nat()))
    var actual = g.apps(v, [source, row, field])
    var wanted = g.apps(v, [expected, row, g.one()])
    g.roots.append(g.pis([row, v], g.eq(actual, wanted)))


def _cover(mut g: Terms, refs: List[Int], sites: List[Int]):
    # Given all observed premises, satisfy any continuation requiring
    # one premise for every site. One judgment per stream.
    var pred = g.variable(g.pi(g.n(), g.prop()))
    var result = g.variable(g.prop())
    var target = List[Int]()
    for i in sites:
        target.append(g.variable(g.app(pred, i)))
    var consume = g.variable(g.pis(target, result))
    var args: List[Int] = [pred, result, consume]
    for site in refs:
        args.append(g.variable(g.app(pred, site)))
    g.roots.append(g.pis(args, result))


def _build(
    pair: Pair, request: List[Int], output: Int, candidate: Bool
) -> Terms:
    """An independent goal graph. No proof, hints or derived keys are inputs."""
    if pair.domain(request) != APPROVED:
        return Terms()
    var g = Terms()
    var k = len(pair.sites)
    var n = len(pair.before)
    var numbers: List[Int] = [g.zero()]
    for i in range(max(n, pair.inputs)):
        numbers.append(g.add(SUCC, numbers[i]))
    # Bind the entire header even when some graph inputs are unused.
    for value in [pair.inputs, k, n, pair.score]:
        g.roots.append(g.eq(numbers[value], numbers[value]))

    var ids = List[Int]()
    var loads = List[Int]()
    var sources = List[Int]()
    var fields = List[Int]()
    var fused = List[Int]()
    var selected = List[Int]()
    for i in range(k):
        ids.append(numbers[i])
    for s in pair.sites:
        # Check the selector against the identity table as well as the data.
        var load = _at(g, ids, s.cast_load)
        loads.append(load)
        g.roots.append(g.eq(numbers[s.producer], load))
        # Evidence must agree with the actual wiring.
        for claim in [
            (s.original, s.loaded),
            (s.score_owner, 0),
            (s.index_owner, 1),
            (s.fused, s.fused_load),
            (s.forwarded, s.field),
            (s.direct_slot, 0),
            (s.call_slot, 1),
        ]:
            g.roots.append(g.eq(numbers[claim[0]], numbers[claim[1]]))
        sources.append(numbers[s.loaded])
        fields.append(numbers[s.stored_field])
        fused.append(numbers[s.fused_load])
        selected.append(numbers[s.field])

    # Compose both tables in the object language, leaving only the row
    # and observation function abstract.
    var old_sources = List[Int]()
    var old_fields = List[Int]()
    for s in pair.sites:
        old_sources.append(_at(g, sources, s.cast_load))
        old_fields.append(_at(g, fields, s.cast_load))

    var casts = List[Int]()
    var calls = List[Int]()
    for j in range(n):
        var b = pair.before[j]
        var a = pair.after[j]
        casts.append(_at(g, ids, b))
        calls.append(_at(g, ids, a))
        var expected = numbers[request[j]]
        var first = len(g.roots)
        _observe(g, _at(g, old_sources, b), _at(g, old_fields, b), expected)
        _observe(g, _at(g, fused, a), _at(g, selected, a), expected)
        if output == j:
            # Select exactly the observation just constructed. New header
            # or site laws cannot silently shift the refutation target.
            g.roots = [g.roots[first + Int(candidate)]]
            return g^

    _cover(g, casts, ids)
    _cover(g, loads, ids)
    _cover(g, calls, ids)
    return g^


def required(pair: Pair, request: List[Int]) -> Terms:
    """Only the complete set, including coverage, can authorize fusion."""
    return _build(pair, request, -1, False)


def route_claim(
    pair: Pair, request: List[Int], output: Int, fused: Bool
) -> Terms:
    """Select the same positive observation required for admission."""
    if output < 0 or output >= len(request):
        return Terms()
    return _build(pair, request, output, fused)
