"""Which tokens from drafts[:accepted] ++ [next] can the host realize?

A live decode has at least one slot. All bounds are zero-based inclusive.
The stop argument is the first EOS index, or any index past the candidates
if the row has no such stop. The stopping policy itself is an input.
"""

from sequences import token
from syntax import Terms, CASE, REC
from logic import falsehood, implies, le, nat_fn, pred, remaining, succ


def end(mut t: Terms, accepted: Int, room: Int, stop: Int) -> Int:
    """Last token written, with 1+room available slots including the first."""
    var r = t.n()
    var e = t.n()
    var z = t.zero()
    var base = t.lams([r, e], z)
    var rest = t.variable(t.pis([r, e], t.nat()))
    var more = succ(t, t.apps(rest, [pred(t, r), pred(t, e)]))
    var out = t.add(CASE, r, z, t.add(CASE, e, z, more))
    var step = t.lams([t.n(), rest, r, e], out)
    return t.apps(t.add(REC, accepted, base, step), [room, stop])


def bound(mut t: Terms, which: Int, k: Int, r: Int, e: Int) -> Int:
    """The loop end is the greatest lower bound of all three limits."""
    var last = end(t, k, r, e)
    var bounds: List[Int] = [k, r, e]
    if which < 3:
        return le(t, last, bounds[which])
    var i = t.n()
    return t.pis(
        [
            i,
            t.variable(le(t, i, k)),
            t.variable(le(t, i, r)),
            t.variable(le(t, i, e)),
        ],
        le(t, i, last),
    )


def clipped(mut t: Terms) -> Int:
    """A tempting shortcut keeps the bonus after clipping the accepted count."""
    var k = t.n()
    var r = t.n()
    var e = t.n()
    var d = nat_fn(t)
    var final = t.n()
    var i = t.n()
    var cut = end(t, k, r, e)
    var same = t.eq(token(t, k, d, final, i), token(t, cut, d, final, i))
    return t.pis([k, r, e, d, final, i, t.variable(le(t, i, cut))], same)


def required(mut t: Terms):
    var k = t.n()
    var r = t.n()
    var e = t.n()
    for j in range(4):
        t.roots.append(t.pis([k, r, e], bound(t, j, k, r, e)))
    t.roots.append(implies(t, clipped(t), falsehood(t)))


def prefix(mut t: Terms, count: Int, d: Int, final: Int, y: Int) -> Int:
    var r = t.n()
    var e = t.n()
    var i = t.n()
    var seen = t.variable(le(t, i, end(t, count, r, e)))
    return t.pis(
        [r, e, i, seen], t.eq(token(t, count, d, final, i), t.app(y, i))
    )
