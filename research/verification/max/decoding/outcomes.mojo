"""External row contract and hypotheses, independent of the driver branches."""

from syntax import Terms, CASE
from logic import advance, le, nat_fn, remaining, succ
from rejection import maximal, scan
import claims
import driver


def expected(
    mut t: Terms,
    field: Int,
    n: Int,
    steps: Int,
    dummy: Int,
    k: Int,
    recovery: Int,
    bonus: Int,
    prompt: Int,
    pos: Int,
) -> Int:
    """When no proposals are present choose column zero of recovery ++ bonus.
    That is the bonus only if the physical recovery width is zero.
    """
    var z = t.zero()
    if field == driver.COUNT:
        return t.add(CASE, steps, z, t.add(CASE, dummy, k, z))
    if field == driver.TOKEN:
        var real = t.add(CASE, remaining(t, n, k), bonus, t.app(recovery, k))
        var at_zero = t.add(CASE, n, bonus, t.app(recovery, z))
        return t.add(CASE, steps, at_zero, t.add(CASE, dummy, real, at_zero))
    var amount = t.add(
        CASE, steps, prompt, t.add(CASE, dummy, succ(t, k), prompt)
    )
    if field == driver.COMMIT:
        return amount
    return advance(t, pos, amount)


def required() -> Terms:
    """Check all four observables against the specification and one another."""
    var t = claims.limits()
    var n = t.n()
    var steps = t.n()
    var dummy = t.n()
    var amd = t.n()
    var m = nat_fn(t)
    var k = t.n()
    var r = nat_fn(t)
    var b = t.n()
    var prompt = t.n()
    var pos = t.n()
    var valid = t.variable(le(t, k, n))
    var best = t.variable(maximal(t, n, m, k))
    t.roots.append(t.pi(n, t.eq(remaining(t, n, n), t.zero())))
    t.roots.append(
        t.pis(
            [steps, dummy, amd, k],
            t.eq(
                driver.gather(t, steps, dummy, amd, k),
                driver.accepted(t, steps, dummy, k),
            ),
        )
    )
    t.roots.append(
        t.pis(
            [n, steps, dummy, k, valid],
            le(t, driver.accepted(t, steps, dummy, k), n),
        )
    )
    var args: List[Int] = [n, steps, dummy, amd, k, r, b, prompt, pos]
    var chain: List[Int] = [
        n,
        m,
        k,
        valid,
        best,
        steps,
        dummy,
        amd,
        r,
        b,
        prompt,
        pos,
    ]
    for field in range(4):
        var want = expected(t, field, n, steps, dummy, k, r, b, prompt, pos)
        var ordinary = driver.observe(
            t, field, n, steps, dummy, amd, k, r, b, prompt, pos
        )
        var optimized = driver.observe(
            t, field, n, steps, dummy, amd, scan(t, n, m), r, b, prompt, pos
        )
        t.roots.append(t.pis(args, t.eq(ordinary, want)))
        t.roots.append(t.pis(chain, t.eq(optimized, want)))
        t.roots.append(t.pis(chain, t.eq(ordinary, optimized)))
    return t^


def capacity(mut t: Terms, n: Int, steps: Int, dummy: Int, prompt: Int) -> Int:
    """A prompt row needs its own chunk. A real row may also earn the bonus."""
    return t.add(CASE, steps, prompt, t.add(CASE, dummy, succ(t, n), prompt))


def guarded() -> Terms:
    var t = required()
    var n = t.n()
    var steps = t.n()
    var d = t.n()
    var k = t.n()
    var a = t.n()
    var prompt = t.n()
    var pos = t.n()
    var limit = t.n()
    var valid = t.variable(le(t, k, n))
    t.roots.append(
        t.pis(
            [n, steps, d, a, k, valid],
            le(t, driver.gather(t, steps, d, a, k), n),
        )
    )
    var need = capacity(t, n, steps, d, prompt)
    var used = driver.commit(t, steps, d, k, prompt)
    var args: List[Int] = [n, steps, d, k, prompt, valid]
    t.roots.append(t.pis(args, le(t, used, need)))
    var small = t.variable(le(t, need, limit))
    t.roots.append(
        t.pis([n, steps, d, k, prompt, valid, limit, small], le(t, used, limit))
    )
    var room = t.variable(le(t, advance(t, pos, need), limit))
    t.roots.append(
        t.pis(
            [n, steps, d, k, prompt, valid, pos, limit, room],
            le(t, advance(t, pos, used), limit),
        )
    )
    return t^
