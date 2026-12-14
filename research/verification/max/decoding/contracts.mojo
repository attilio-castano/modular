"""Propositions a reviewer reconstructs from the graph and the caller."""

from syntax import Terms, CASE
from logic import le, nat_fn
from projection import Project, bank, best, numeral, score
from rejection import forward, scan
import budget
import effects
import marker
import handoff
import schedule


def _count(mut t: Terms, g: Project, source: Int) -> Int:
    """Append the count laws. Return the weighted result claim for refutation.
    """
    var n = t.n()
    var inputs = bank(t)
    var row = t.n()
    var k = t.n()
    var valid = t.variable(le(t, k, n))
    var left = t.apps(inputs, [t.zero(), row])
    var right = g.materialize(t, t.apps(inputs, [t.zero(), row]))
    var want = t.apps(inputs, [numeral(t, source), row])
    var answer = scan(t, n, want)
    var first = forward(t, n, right, numeral(t, g.start), g.initial(t, n))
    var result = t.add(CASE, numeral(t, g.index), score(t, g, n, left, k), k)
    var maximal_index = t.variable(best(t, g, n, left, k))
    t.roots.append(t.pis([n, inputs, row], le(t, answer, n)))
    t.roots.append(t.pis([n, inputs, row], best(t, g, n, left, answer)))
    var weighted = t.pis(
        [n, inputs, row, k, valid, maximal_index], t.eq(result, answer)
    )
    t.roots.append(weighted)
    t.roots.append(t.pis([n, inputs, row], t.eq(first, answer)))
    # Replace global maximality with local comparison rules plus coverage.
    var x = t.n()
    var costs = t.lam(x, score(t, g, n, left, x))
    var visited = schedule.subset(t)
    var reduced = t.variable(schedule.tree(t, n, costs, visited, k))
    var full = t.variable(schedule.full(t, n, visited))
    t.roots.append(
        t.pis([n, inputs, row, k, visited, reduced, full], t.eq(result, answer))
    )
    return weighted


def weighted_count(g: Project, source: Int) -> Terms:
    var t = Terms()
    var claim = _count(t, g, source)
    t.roots = [claim]
    return t^


def position(g: Project, side: Int) raises -> Terms:
    if side not in [0, 1]:
        raise Error("invalid driver side")
    var t = Terms()
    effects.required(t, g.post, side)
    return t^


def marker_claim() -> Terms:
    """Independent of both programs. This lemma cannot authorize a rewrite."""
    var t = Terms()
    marker.required(t)
    return t^


def requested(
    g: Project, request: List[Int], name: String, rollback: Int = -1
) raises -> Terms:
    """Reconstruct a specific cumulative contract from a complete block."""
    if (
        not len(g.post)
        or len(request) != 1
        or request[0] != 0
        or name not in ["count", "tokens", "driver", "handoff"]
    ):
        raise Error("unknown claim or unsupported driver")
    if name == "handoff":
        if rollback not in [
            handoff.PREVIOUS,
            handoff.CURRENT,
            handoff.GENERATED,
        ]:
            raise Error("handoff requires a recognized next batch")
    elif rollback != -1:
        raise Error("only handoff observes a next batch")
    var t = Terms()
    schedule.existence(t)
    _ = _count(t, g, request[0])
    if name != "count":
        _tokens(t, g, name, rollback)
    return t^


def _tokens(mut t: Terms, g: Project, name: String, rollback: Int):
    """Specialize the two counts to the same greedy comparison."""
    var n = t.n()
    var b = t.n()
    var d = nat_fn(t)
    var y = nat_fn(t)
    var k = t.n()
    var m = budget.mask(t, b, d, y)
    var loop = forward(
        t, n, g.materialize(t, m), numeral(t, g.start), g.initial(t, n)
    )
    var result = t.add(CASE, numeral(t, g.index), score(t, g, n, m, k), k)
    var i = t.n()
    var costs = t.lam(i, score(t, g, n, m, i))
    var s = schedule.subset(t)
    var tree = t.variable(schedule.tree(t, n, costs, s, k))
    var covers = t.variable(schedule.full(t, n, s))
    for what in range(3):
        var old = budget.fact(
            t, what, n, b, d, y, result, budget.selected(t, n, y, result)
        )
        var new = budget.fact(
            t, what, n, b, d, y, loop, budget.selected(t, n, y, loop)
        )
        t.roots.append(t.pis([n, b, d, y, k, s, tree, covers], old))
        t.roots.append(t.pis([n, b, d, y], new))
    if name == "tokens":
        return
    effects.required(t, g.post)
    var step = t.n()
    var pos = t.n()
    var flag = t.n()
    for side in range(2):
        var args: List[Int] = [n, b, d, y]
        if not side:
            args.extend([k, s, tree, covers])
        args.extend([step, pos, flag])
        var facts = effects.decode_laws(
            t,
            g.post,
            side,
            n,
            b,
            d,
            y,
            loop if side else result,
            step,
            pos,
            flag,
        )
        for proposition in facts:
            t.roots.append(t.pis(args, proposition))
    if name != "handoff":
        return
    handoff.correction(t, rollback)
    for side in range(2):
        var params: List[Int] = [n, b, d, y]
        if not side:
            params.extend([k, s, tree, covers])
        params.extend([step, pos, flag])
        handoff.applied(
            t,
            rollback,
            g.post,
            side,
            params,
            loop if side else result,
            step,
            pos,
            flag,
        )
