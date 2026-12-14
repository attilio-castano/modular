"""Propose proofs for the expected driver or a supplied list of operands."""

from syntax import Terms, CASE
import driver
from deduction import cases, refl, transport
from logic import advance, succ, pred, falsehood, truth
import effects


def reference(
    direct_chain: Bool = False, direct_scan: Bool = False
) -> List[Int]:
    """The expected sequence is independent of extracted operands."""
    var side: List[Int] = [
        0,
        3,
        4,
        15,
        5,
        6,
        16,
        8,
        3,
        7,
        9,
        0,
        7,
        10,
        0,
        15,
        6,
        13,
        11,
        0,
        6,
        11,
        12,
        14,
    ]
    var both = side.copy()
    # Either gather can consume the clamped count without a second select.
    if direct_chain:
        both[22] = 6
    if direct_scan:
        side[22] = 6
    both.extend(side^)
    return both^


def prove(mut p: Terms, code: List[Int]):
    """Split on logical prefill. Each branch reduces by computation."""
    var n = p.n()
    var d = p.n()
    var k = p.n()
    var q = p.n()
    var pos = p.n()
    var params: List[Int] = [d, k, q, pos]
    var wanted = effects.expected(p, n, d, k, q, pos)
    var prefill = effects.expected(p, p.zero(), d, k, q, pos)
    var decode = effects.expected(p, succ(p, n), d, k, q, pos)
    for side in range(2):
        var actual = effects.stores(p, code, side, n, d, k, q, pos)
        for j in range(effects.FIELDS):
            var body = p.pis(params, p.eq(actual[j], wanted[j]))
            var base = p.lams(params, refl(p, prefill[j]))
            var step = p.lams(params, refl(p, decode[j]))
            p.roots.append(cases(p, n, body, base, step))


def _flags(
    mut p: Terms,
    code: List[Int],
    side: Int,
    n: Int,
    d: Int,
    k: Int,
    q: Int,
    pos: Int,
) -> List[Int]:
    """For one step branch, try both cases of the absence flag."""
    var actual = effects.stores(p, code, side, n, d, k, q, pos)
    var wanted = effects.expected(p, n, d, k, q, pos)
    var real = effects.expected(p, n, p.zero(), k, q, pos)
    var absent = effects.expected(p, n, succ(p, d), k, q, pos)
    var params: List[Int] = [k, q, pos]
    var result = List[Int]()
    for j in range(effects.FIELDS):
        var body = p.pis(params, p.eq(actual[j], wanted[j]))
        var base = p.lams(params, refl(p, real[j]))
        var step = p.lams(params, refl(p, absent[j]))
        result.append(cases(p, d, body, base, step))
    return result^


def adapt(mut p: Terms, code: List[Int]):
    """Split on prefill and absence. Leave counts and positions symbolic.

    Each leaf proposes reflexivity of the specification. It type-checks
    only if the submitted store reduces to the same expression.
    """
    var n = p.n()
    var d = p.n()
    var k = p.n()
    var q = p.n()
    var pos = p.n()
    var params: List[Int] = [d, k, q, pos]
    var wanted = effects.expected(p, n, d, k, q, pos)
    for side in range(2):
        var actual = effects.stores(p, code, side, n, d, k, q, pos)
        var a = _flags(p, code, side, p.zero(), d, k, q, pos)
        var b = _flags(p, code, side, succ(p, n), d, k, q, pos)
        for j in range(effects.FIELDS):
            var body = p.pis(params, p.eq(actual[j], wanted[j]))
            p.roots.append(cases(p, n, body, a[j], b[j]))


def refute_position(code: List[Int], side: Int) -> Terms:
    """One accepted draft commits two tokens, even when prompt length is one."""
    var p = Terms()
    var n = p.n()
    var d = p.n()
    var k = p.n()
    var q = p.n()
    var pos = p.n()
    var actual = effects.stores(p, code, side, n, d, k, q, pos)
    var wanted = effects.expected(p, n, d, k, q, pos)
    var j = effects.POSITION
    var asserted = p.variable(
        p.pis([n, d, k, q, pos], p.eq(actual[j], wanted[j]))
    )
    var one = p.one()
    var example = p.apps(asserted, [one, p.zero(), one, one, p.zero()])
    var x = p.n()
    var small = p.add(CASE, pred(p, x), truth(p), falsehood(p))
    var absurd = transport(p, x, small, example, refl(p, p.zero()))
    p.roots.append(p.lam(asserted, absurd))
    return p^


def decode(
    mut p: Terms,
    gather: Int,
    specialized: List[Int],
    bounds: Int,
    side: Int,
    raw: Int,
    args: List[Int],
    code: List[Int],
) -> Int:
    """Return the stored position theorem after proving both flag cases."""
    import budget
    import budget_proof
    import response_proof
    from deduction import flip

    var n = args[0]
    var b = args[1]
    var d = args[2]
    var y = args[3]
    var step = p.n()
    var prior = p.n()
    var flag = p.n()
    var claims = effects.decode_laws(
        p, code, side, n, b, d, y, raw, step, prior, flag
    )
    var full = p.apps(p.use(specialized[budget.LIMIT]), args)
    var seq = p.apps(p.use(specialized[budget.SEQUENCE]), args)
    var z = p.zero()
    var unit = refl(p, z)
    var read = p.apps(p.use(gather), [n, y, z, unit])
    var rev = flip(p, budget.selected(p, n, y, z), read)
    var x = p.n()
    var body = budget.fact(p, budget.SEQUENCE, n, b, d, y, z, x)
    var empty = transport(p, x, body, rev, budget_proof.zero_sequence(p, d, y))
    var base: List[Int] = [
        full,
        seq,
        refl(p, succ(p, raw)),
        refl(p, advance(p, prior, succ(p, raw))),
    ]
    var absent: List[Int] = [
        unit,
        empty,
        refl(p, p.one()),
        refl(p, succ(p, prior)),
    ]
    var params = args.copy()
    params.extend([step, prior])
    var conclusions = List[Int]()
    for i in range(len(base)):
        conclusions.append(len(p.roots))
        p.roots.append(
            p.lams(params, cases(p, flag, claims[i], base[i], absent[i]))
        )
    params.append(flag)
    var count = effects.stores(
        p, code, side, succ(p, step), flag, raw, p.one(), prior
    )[1]
    var prefix = p.apps(p.use(conclusions[driver.TOKEN]), params)
    var realized = response_proof.restrict(p, bounds, prefix, count)
    p.roots.append(p.lams(params, realized))
    return conclusions[driver.POSITION]
