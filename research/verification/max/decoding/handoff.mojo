"""One carried row in the overlap pipeline.

Let p be the position before the one-token decode, k its accepted count,
n the previous verification width. MAX optimistically staged p+1+n and
then adds the signed delta k-u. State the exact integer equation over
naturals as x+u = (p+1+n)+k so no truncated subtraction can mask a bug.
"""

from syntax import Terms
from logic import advance, nat_fn, succ
import effects
import scatter

# Tensor arguments in the one-device execution region. These identify
# three different widths even when all three have equal numeric values.
comptime CURRENT = 10
comptime GENERATED = 12
comptime PREVIOUS = 13


def selected(source: Int, n: Int, w: Int, g: Int) -> Int:
    """Read the width selected in the inspected handoff."""
    if source == PREVIOUS:
        return n
    if source == CURRENT:
        return w
    debug_assert(source == GENERATED)
    return g


def balance(
    mut t: Terms, p: Int, n: Int, k: Int, used: Int, output: Int
) -> Int:
    var optimistic = advance(t, succ(t, p), n)
    return t.eq(advance(t, output, used), advance(t, optimistic, k))


def equation(mut t: Terms, source: Int) -> Int:
    """The projected operation has to work at every change of width."""
    var p = t.n()
    var n = t.n()
    var w = t.n()
    var g = t.n()
    var k = t.n()
    var goal = advance(t, succ(t, p), k)
    var expr = balance(t, p, n, k, selected(source, n, w, g), goal)
    return t.pis([p, n, w, g, k], expr)


def width_claim(source: Int) -> Terms:
    var t = Terms()
    t.roots.append(equation(t, source))
    return t^


def laws(mut t: Terms, source: Int):
    """Swap two increments, cancel either argument, identify the only width."""
    from arithmetic import increments

    increments(t)
    correction(t, source)


def correction(mut t: Terms, source: Int):
    """Which width both solves the equation and is forced by it?"""
    var n = t.n()
    var k = t.n()
    var p = t.n()
    var u = t.n()
    var goal = advance(t, succ(t, p), k)
    var valid = t.variable(balance(t, p, n, k, u, goal))
    t.roots.append(t.pis([p, n, k, u, valid], t.eq(u, n)))
    t.roots.append(equation(t, source))


def applied(
    mut t: Terms,
    source: Int,
    code: List[Int],
    side: Int,
    args: List[Int],
    raw: Int,
    step: Int,
    prior: Int,
    flag: Int,
):
    """The actual stored block position solves the equation uniquely."""
    var n = args[0]
    var out = effects.stores(
        t, code, side, succ(t, step), flag, raw, t.one(), prior
    )
    var w = t.n()
    var g = t.n()
    var used = selected(source, n, w, g)
    var params = args.copy()
    params.extend([w, g])
    var stored = out[effects.POSITION]
    t.roots.append(t.pis(params, balance(t, prior, n, out[1], used, stored)))
    var x = t.n()
    var h = t.variable(balance(t, prior, n, out[1], used, x))
    var direct = params.copy()
    direct.extend([x, h])
    t.roots.append(t.pis(direct, t.eq(x, stored)))

    # Scatter the signed delta (accepted - used) with a shared offset
    # of +used. In this representation the zero initial delta is used,
    # and each write is the corresponding accepted count.
    var length = t.n()
    var tags = nat_fn(t)
    var counts = nat_fn(t)
    var src = t.n()
    var same = t.variable(scatter.agrees(t, length, tags, src))
    params.extend([length, tags, counts, src, same])
    params.extend(scatter.witness(t, length, tags, src))
    params.append(t.variable(t.eq(t.app(counts, src), out[1])))
    var update = scatter.run(t, length, tags, counts, used)
    t.roots.append(t.pis(params, balance(t, prior, n, update, used, stored)))
    var observed = t.variable(balance(t, prior, n, update, used, x))
    params.extend([x, observed])
    t.roots.append(t.pis(params, t.eq(x, stored)))
