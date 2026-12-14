"""Natural-valued sequences with a finite prefix and one final element."""

from syntax import Terms, CASE, REC
from logic import nat_fn, pred, remaining


def different(mut t: Terms, x: Int, y: Int) -> Int:
    """Return zero exactly on equal identifiers, one otherwise."""
    var i = t.n()
    var base = t.lam(i, t.add(CASE, i, t.zero(), t.one()))
    var prev = nat_fn(t)
    var step = t.lams(
        [t.n(), prev, i], t.add(CASE, i, t.one(), t.app(prev, pred(t, i)))
    )
    return t.app(t.add(REC, x, base, step), y)


def token(mut t: Terms, count: Int, drafts: Int, final: Int, i: Int) -> Int:
    return t.add(CASE, remaining(t, count, i), final, t.app(drafts, i))
