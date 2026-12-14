"""Build untrusted terms from caller intent and optional operand hints."""

from syntax import Terms
from logic import le, nat_fn
from projection import Project, bank, best, score
from rejection import scan
from deduction import refl
import budget
import budget_proof
import range_proof
import limits
import order
import effects
import effect_proof
import response_proof
import handoff_proof
import scatter_proof
import marker_proof
import scan_proof
import schedule
import slicing
import tree_proof
import tree_examples


def _count(
    mut p: Terms, mut conclusions: List[Int], reference: Project
) -> Tuple[Int, Int]:
    """Return the tree and loop facts needed to specialize to greedy sampling.
    """
    var transfer = range_proof.prove(p, reference)

    var tree_laws = tree_proof.prove(p, limits.TRANSITIVE)
    var existence = len(p.roots)
    tree_examples.prove(p, limits.SMALLER)
    conclusions.append(p.roots[existence])
    var n = p.n()
    var inputs = bank(p)
    var row = p.n()
    var k = p.n()
    var valid = p.variable(le(p, k, n))
    var m = p.apps(inputs, [p.zero(), row])
    var value = scan(p, n, m)
    var ok = p.apps(p.use(scan_proof.IN_RANGE), [n, m])
    var spec = p.apps(p.use(scan_proof.IS_MAX), [n, m])
    var maximizes = p.apps(
        p.use(transfer.from_spec),
        [n, m, value, ok, spec],
    )
    var chosen = p.variable(best(p, reference, n, m, k))
    var top = p.apps(
        p.use(transfer.to_spec),
        [n, m, k, valid, chosen],
    )
    var eq = p.apps(p.use(scan_proof.EQUAL), [n, m, k, valid, top])
    var count = len(p.roots)
    p.roots.append(p.lams([n, inputs, row], ok))
    p.roots.append(p.lams([n, inputs, row], maximizes))
    var winner = len(p.roots)
    p.roots.append(p.lams([n, inputs, row, k, valid, chosen], eq))
    var scan_result = len(p.roots)
    p.roots.append(p.lams([n, inputs, row], refl(p, value)))
    slicing.take(conclusions, p, count)
    var i = p.n()
    var costs = p.lam(i, score(p, reference, n, m, i))
    var s = schedule.subset(p)
    var tree = p.variable(schedule.tree(p, n, costs, s, k))
    var full = p.variable(schedule.full(p, n, s))
    var bound = p.apps(p.use(tree_laws.valid), [n, costs, s, k, tree])
    var maximum = p.apps(p.use(tree_laws.maximal), [n, costs, s, k, tree, full])
    var hypotheses: List[Int] = [n, inputs, row, k, s, tree, full]
    var substitution: List[Int] = [n, inputs, row, k, bound, maximum]
    var selected = p.apps(p.use(winner), substitution)
    var tree_result = len(p.roots)
    p.roots.append(p.lams(hypotheses, selected))
    conclusions.append(p.roots[tree_result])
    return tree_result, scan_result


def _specialize(
    mut p: Terms,
    g: Project,
    tree_result: Int,
    scan_result: Int,
    name: String,
    direct_chain: Bool,
    direct_scan: Bool,
    hint: List[Int],
    mut conclusions: List[Int],
):
    """Instantiate the comparison, then prove only the requested extensions."""
    var laws = budget_proof.prove(p)
    var n = p.n()
    var b = p.n()
    var d = nat_fn(p)
    var y = nat_fn(p)
    var k = p.n()
    var m = budget.mask(p, b, d, y)
    var inputs = p.lams([p.n(), p.n()], m)
    var i = p.n()
    var costs = p.lam(i, score(p, g, n, m, i))
    var s = schedule.subset(p)
    var tree = p.variable(schedule.tree(p, n, costs, s, k))
    var full = p.variable(schedule.full(p, n, s))
    var selected = p.apps(
        p.use(tree_result), [n, inputs, p.zero(), k, s, tree, full]
    )
    var loop = p.apps(p.use(scan_result), [n, inputs, p.zero()])
    var chain_claims = List[Int]()
    var scan_claims = List[Int]()
    var tokens = len(p.roots)
    for what in range(3):
        var law = p.use(laws.transferred[what])
        var old = p.apps(law, [n, b, d, y, k, selected])
        var new = p.apps(law, [n, b, d, y, scan(p, n, m), loop])
        chain_claims.append(len(p.roots))
        p.roots.append(p.lams([n, b, d, y, k, s, tree, full], old))
        scan_claims.append(len(p.roots))
        p.roots.append(p.lams([n, b, d, y], new))
    slicing.take(conclusions, p, tokens)
    if name == "tokens":
        return
    var stores = len(p.roots)
    if hint:
        effect_proof.adapt(p, hint)
    else:
        effect_proof.prove(p, effect_proof.reference(direct_chain, direct_scan))
    slicing.take(conclusions, p, stores)
    var bounds = len(p.roots)
    response_proof.prove(p)
    var decode = len(p.roots)
    # The store laws above depend on the actual gather. In a real decode
    # the step count is a successor, so the conditional gather reduces to
    # the direct one. Both use the same proof here. The reader reconstructs
    # its goals from the actual operands even in this case.
    var decisions = hint.copy() if hint else effect_proof.reference()
    var chain_position = effect_proof.decode(
        p,
        laws.gather,
        chain_claims,
        bounds,
        0,
        k,
        [n, b, d, y, k, s, tree, full],
        decisions,
    )
    var scan_position = effect_proof.decode(
        p,
        laws.gather,
        scan_claims,
        bounds,
        1,
        scan(p, n, m),
        [n, b, d, y],
        decisions,
    )
    slicing.take(conclusions, p, decode)
    if name != "handoff":
        return
    var correction = handoff_proof.laws(p)
    slicing.take(conclusions, p, correction.forced)
    var mapped = scatter_proof.prove(p, correction.cancel_right)
    var application = len(p.roots)
    handoff_proof.applied(
        p,
        correction,
        mapped,
        chain_position,
        decisions,
        0,
        k,
        [n, b, d, y, k, s, tree, full],
    )
    handoff_proof.applied(
        p,
        correction,
        mapped,
        scan_position,
        decisions,
        1,
        scan(p, n, m),
        [n, b, d, y],
    )
    slicing.take(conclusions, p, application)


def claim(
    name: String,
    direct_chain: Bool = False,
    direct_scan: Bool = False,
    hint: List[Int] = List[Int](),
) raises -> Terms:
    """Propose a proof for the requested observations, including shared lemmas.
    """
    var block = name in ["driver", "handoff"]
    if hint:
        if not block or direct_chain or direct_scan:
            raise Error("unexpected operand hint")
        effects.validate(hint)
    if not block and (direct_chain or direct_scan):
        raise Error("this claim has no gather")
    if not block and name not in ["count", "tokens", "marker"]:
        raise Error("unknown claim")
    var p = limits.proofs()
    var conclusions = List[Int]()
    if name == "marker":
        var end = order.self_difference(p)
        var laws = budget_proof.prove(p)
        var start = len(p.roots)
        marker_proof.prove(p, laws.same, end)
        slicing.take(conclusions, p, start)
    else:
        var reference = range_proof.reference()
        var tree, loop = _count(p, conclusions, reference)
        if name != "count":
            _specialize(
                p,
                reference,
                tree,
                loop,
                name,
                direct_chain,
                direct_scan,
                hint,
                conclusions,
            )
    p.roots = conclusions^
    return slicing.compact(p)
