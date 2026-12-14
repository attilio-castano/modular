"""Transport the graph result through all branches of the block driver.

Here n is the effective number of drafts and width the physical number of
columns in the mask. Per-row exports can set n to zero at full width.
"""

from syntax import Terms
from logic import advance, le, nat_fn, succ
from deduction import cases, chain, flip, refl, transport
from rejection import maximal, scan
from outcomes import capacity, expected
import order
import driver
import limits
import scan_proof

comptime GATHER = 24
comptime SAFE_INDEX = 25
comptime FIRST_ROW = 26


def _index(mut p: Terms):
    var n = p.n()
    var d = p.n()
    var a = p.n()
    var k = p.n()
    var zero = p.zero()
    var sn = succ(p, n)
    var unit = refl(p, zero)
    # In prefill both gather expressions reduce to zero. In a nonempty
    # batch both select the accepted count, including any dummy override.
    var prefill = p.eq(driver.gather(p, zero, d, a, k), zero)
    var count = driver.accepted(p, sn, d, k)
    var nonempty = p.eq(driver.gather(p, sn, d, a, k), count)
    var empty = cases(p, a, prefill, unit, unit)
    var same = refl(p, count)
    var full = cases(p, a, nonempty, same, same)
    var eq = p.eq(driver.gather(p, n, d, a, k), driver.accepted(p, n, d, k))
    var at_n = cases(p, n, eq, p.app(empty, a), p.app(full, a))
    p.roots.append(p.lams([n, d, a, k], p.app(at_n, n)))

    # The physical width is independent of the prefill test above.
    var width = p.n()
    var ok = le(p, k, width)
    var premise = p.variable(ok)
    var goal = le(p, driver.accepted(p, n, d, k), width)
    var any_n = p.pi(premise, goal)
    var nil = p.lam(premise, unit)
    var yes = premise
    var at_d = cases(p, d, le(p, count, width), yes, unit)
    var step = p.lam(yes, p.app(at_d, d))
    var proof = cases(p, n, any_n, nil, step)
    p.roots.append(p.lams([width, n, d, k], p.app(proof, n)))


def _normal(
    mut p: Terms,
    field: Int,
    width: Int,
    n: Int,
    d: Int,
    a: Int,
    k: Int,
    r: Int,
    b: Int,
    prompt: Int,
    pos: Int,
) -> Int:
    """The equations are definitional after splitting the three conditions."""
    var zero = p.zero()
    var sn = succ(p, n)
    var sd = succ(p, d)
    var at_n = driver.observe(p, field, width, n, d, a, k, r, b, prompt, pos)
    var eq = p.eq(at_n, expected(p, field, width, n, d, k, r, b, prompt, pos))
    var empty = expected(p, field, width, zero, d, k, r, b, prompt, pos)
    var pre = p.eq(
        driver.observe(p, field, width, zero, d, a, k, r, b, prompt, pos), empty
    )
    var base = cases(p, a, pre, refl(p, empty), refl(p, empty))

    var real = expected(p, field, width, sn, zero, k, r, b, prompt, pos)
    var real_case = p.eq(
        driver.observe(p, field, width, sn, zero, a, k, r, b, prompt, pos), real
    )
    var present = cases(p, a, real_case, refl(p, real), refl(p, real))
    var dummy = expected(p, field, width, sn, sd, k, r, b, prompt, pos)
    var dummy_case = p.eq(
        driver.observe(p, field, width, sn, sd, a, k, r, b, prompt, pos), dummy
    )
    var absent = cases(p, a, dummy_case, refl(p, dummy), refl(p, dummy))
    var rest = p.eq(
        driver.observe(p, field, width, sn, d, a, k, r, b, prompt, pos),
        expected(p, field, width, sn, d, k, r, b, prompt, pos),
    )
    var step = cases(p, d, rest, p.app(present, a), p.app(absent, a))
    var all_rows = cases(p, n, eq, p.app(base, a), p.app(step, d))
    return p.lams([width, n, d, a, k, r, b, prompt, pos], p.app(all_rows, n))


def _field(mut p: Terms, field: Int):
    var n = p.n()
    var width = p.n()
    var m = nat_fn(p)
    var k = p.n()
    var d = p.n()
    var a = p.n()
    var r = nat_fn(p)
    var b = p.n()
    var prompt = p.n()
    var pos = p.n()
    var args: List[Int] = [width, n, d, a, k, r, b, prompt, pos]
    var ref_index = len(p.roots)
    p.roots.append(_normal(p, field, width, n, d, a, k, r, b, prompt, pos))
    var valid = p.variable(le(p, k, width))
    var best = p.variable(maximal(p, width, m, k))
    var hs: List[Int] = [width, m, k, valid, best, n, d, a, r, b, prompt, pos]
    var eq = p.apps(p.use(scan_proof.EQUAL), [width, m, k, valid, best])
    var ordinary = p.apps(p.use(ref_index), args)
    var want = expected(p, field, width, n, d, k, r, b, prompt, pos)
    var x = p.n()
    var observed = driver.observe(
        p, field, width, n, d, a, x, r, b, prompt, pos
    )
    var optimized = transport(p, x, p.eq(observed, want), eq, ordinary)
    p.roots.append(p.lams(hs, optimized))
    var before = driver.observe(p, field, width, n, d, a, k, r, b, prompt, pos)
    var after = driver.observe(
        p, field, width, n, d, a, scan(p, width, m), r, b, prompt, pos
    )
    var same = chain(p, before, ordinary, flip(p, after, optimized))
    p.roots.append(p.lams(hs, same))


def guarded() -> Terms:
    """Prove normalization, equivalence and the row capacity bounds."""
    var p = limits.proofs()
    _ = order.self_difference(p)
    _index(p)
    for field in range(4):
        _field(p, field)
    var n = p.n()
    var width = p.n()
    var d = p.n()
    var k = p.n()
    var a = p.n()
    var prompt = p.n()
    var pos = p.n()
    var cap = p.n()
    var valid = p.variable(le(p, k, width))
    var count = p.apps(p.use(SAFE_INDEX), [width, n, d, k, valid])
    var x = p.n()
    var eq = p.apps(p.use(GATHER), [n, d, a, k])
    var read = driver.gather(p, n, d, a, k)
    var ok = transport(p, x, le(p, x, width), flip(p, read, eq), count)
    p.roots.append(p.lams([width, n, d, a, k, valid], ok))
    var need = capacity(p, width, n, d, prompt)
    var used = driver.commit(p, n, d, k, prompt)
    var sn = succ(p, n)
    var prompt_fits = p.app(p.use(order.SELF), prompt)
    var base = p.lam(valid, prompt_fits)
    var keep = valid
    var at_d = le(
        p, driver.commit(p, sn, d, k, prompt), capacity(p, width, sn, d, prompt)
    )
    var step = p.lam(keep, p.app(cases(p, d, at_d, keep, prompt_fits), d))
    var goal = p.pi(valid, le(p, used, need))
    var all_rows = p.app(cases(p, n, goal, base, step), n)
    var result = p.app(all_rows, valid)
    p.roots.append(p.lams([width, n, d, k, prompt, valid], result))
    var small = p.variable(le(p, need, cap))
    var commit_ok = p.apps(
        p.use(limits.TRANSITIVE), [need, used, cap, result, small]
    )
    p.roots.append(
        p.lams([width, n, d, k, prompt, valid, cap, small], commit_ok)
    )
    var room = p.variable(le(p, advance(p, pos, need), cap))
    var fits = p.apps(p.use(limits.FITS), [need, pos, used, cap, result, room])
    p.roots.append(
        p.lams([width, n, d, k, prompt, valid, pos, cap, room], fits)
    )
    return p^
