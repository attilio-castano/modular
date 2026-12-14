"""Logical writes to one destination in an arbitrary scatter order.

At step i a zero tag misses this row. Tag 1+s writes the value from
source s. A valid carried row has a witness write and all hits name
the same source. A row with no writes keeps its initial value.
"""

from syntax import Terms, CASE, REC
from logic import either, falsehood, implies, lt, nat_fn, pred, succ, advance


def write(mut t: Terms, tag: Int, values: Int, old: Int) -> Int:
    return t.add(CASE, tag, old, t.app(values, pred(t, tag)))


def run(mut t: Terms, n: Int, tags: Int, values: Int, seed: Int) -> Int:
    var i = t.n()
    var old = t.n()
    var step = t.lams([i, old], write(t, t.app(tags, i), values, old))
    return t.add(REC, n, seed, step)


def misses(mut t: Terms, n: Int, tags: Int) -> Int:
    var j = t.n()
    return t.pis([j, t.variable(lt(t, j, n))], t.eq(t.app(tags, j), t.zero()))


def agrees(mut t: Terms, n: Int, tags: Int, src: Int) -> Int:
    var j = t.n()
    var tag = t.app(tags, j)
    var hit = t.eq(tag, succ(t, src))
    return t.pis(
        [j, t.variable(lt(t, j, n))], either(t, t.eq(tag, t.zero()), hit)
    )


def witness(mut t: Terms, n: Int, tags: Int, src: Int) -> List[Int]:
    var j = t.n()
    return [
        j,
        t.variable(lt(t, j, n)),
        t.variable(t.eq(t.app(tags, j), succ(t, src))),
    ]


def agreement(mut t: Terms, guarded: Bool) -> Int:
    """Compare any two orders, allowing a different number of misses."""
    var src = t.n()
    var values = nat_fn(t)
    var seed = t.n()
    var params: List[Int] = [src, values, seed]
    var results = List[Int]()
    for _ in range(2):
        var n = t.n()
        var tags = nat_fn(t)
        params.extend([n, tags])
        if guarded:
            params.append(t.variable(agrees(t, n, tags, src)))
        params.extend(witness(t, n, tags, src))
        results.append(run(t, n, tags, values, seed))
    return t.pis(params, t.eq(results[0], results[1]))


def required(mut t: Terms):
    var n = t.n()
    var tags = nat_fn(t)
    var values = nat_fn(t)
    var seed = t.n()
    var out = run(t, n, tags, values, seed)
    var none = t.variable(misses(t, n, tags))
    var common: List[Int] = [n, tags, values, seed]
    var empty = common.copy()
    empty.append(none)
    t.roots.append(t.pis(empty, t.eq(out, seed)))
    var src = t.n()
    var mapped = common.copy()
    mapped.extend([src, t.variable(agrees(t, n, tags, src))])
    mapped.extend(witness(t, n, tags, src))
    t.roots.append(t.pis(mapped, t.eq(out, t.app(values, src))))
    t.roots.append(agreement(t, True))
    t.roots.append(implies(t, agreement(t, False), falsehood(t)))
    # Encode signed adjustments with a common offset u. A zero delta
    # is encoded by u itself. Initialization is observable on a miss.
    var x = t.n()
    var staged = t.n()
    var h = t.variable(t.eq(advance(t, x, seed), advance(t, staged, out)))
    empty.extend([x, staged, h])
    t.roots.append(t.pis(empty, t.eq(x, staged)))
