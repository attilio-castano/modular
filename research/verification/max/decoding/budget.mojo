"""Real greedy rows with a per-request verification budget.

Represent the out-of-vocabulary placeholder by zero and a token x by S x.
This is an injective *mathematical* encoding. The GPU still uses -1.
The target stream includes its bonus at position n.
"""

from sequences import different, token
from syntax import Terms, CASE
from logic import falsehood, implies, le, lt, nat_fn, remaining, succ
from rejection import first, scan
import driver

comptime LIMIT = 0
comptime STOP = 1
comptime SEQUENCE = 2


def mask(
    mut t: Terms, budget: Int, drafts: Int, targets: Int, wrong: Bool = False
) -> Int:
    var i = t.n()
    var live = remaining(t, budget, i)
    var absent = t.one() if wrong else t.zero()
    var id_ = t.add(CASE, live, absent, succ(t, t.app(drafts, i)))
    return t.lam(i, different(t, id_, succ(t, t.app(targets, i))))


def selected(mut t: Terms, n: Int, targets: Int, k: Int) -> Int:
    """The driver's gather for a real decode row, including the bonus."""
    var z = t.zero()
    return driver.observe(
        t, driver.TOKEN, n, t.one(), z, z, k, targets, t.app(targets, n), z, z
    )


def fact(
    mut t: Terms,
    which: Int,
    n: Int,
    b: Int,
    draft: Int,
    target: Int,
    k: Int,
    last: Int,
) -> Int:
    """A budget cap, first disagreement, and the committed token at every index.
    """
    if which == LIMIT:
        return le(t, k, b)
    if which == STOP:
        return t.pis(
            [
                t.variable(lt(t, k, n)),
                t.variable(lt(t, k, b)),
                t.variable(t.eq(t.app(draft, k), t.app(target, k))),
            ],
            falsehood(t),
        )
    var i = t.n()
    var actual = token(t, k, draft, last, i)
    return t.pis([i, t.variable(le(t, i, k))], t.eq(actual, t.app(target, i)))


def wrong_limit(mut t: Terms) -> Int:
    var n = t.n()
    var b = t.n()
    var d = nat_fn(t)
    var y = nat_fn(t)
    var k = scan(t, n, mask(t, b, d, y, True))
    return t.pis([n, b, d, y], le(t, k, b))


def required(mut t: Terms):
    """Closed support lemmas and a driver contract for either implementation."""
    var n = t.n()
    var b = t.n()
    var i = t.n()
    var d = nat_fn(t)
    var y = nat_fn(t)
    var z = t.zero()
    t.roots.append(t.pi(n, t.eq(different(t, n, n), z)))
    t.roots.append(
        t.pis([n, b, t.variable(t.eq(different(t, n, b), z))], t.eq(n, b))
    )
    var m = mask(t, b, d, y)
    var k = first(t, n, m)
    for what in range(3):
        var claim = fact(t, what, n, b, d, y, k, t.app(y, k))
        t.roots.append(t.pis([n, b, d, y], claim))
    t.roots.append(
        t.pis(
            [n, y, i, t.variable(le(t, i, n))],
            t.eq(selected(t, n, y, i), t.app(y, i)),
        )
    )
    t.roots.append(implies(t, wrong_limit(t), falsehood(t)))
    var correct = t.variable(t.eq(i, scan(t, n, m)))
    for what in range(3):
        var claim = fact(t, what, n, b, d, y, i, selected(t, n, y, i))
        t.roots.append(t.pis([n, b, d, y, i, correct], claim))
