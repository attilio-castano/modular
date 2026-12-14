"""Propose a refutation of one false observation, independently of the goals."""

from model import Pair, APPROVED
from syntax import CASE, REC, REFL, SUBST, SUCC, Terms


def _absurd(mut p: Terms, a: Int, b: Int, eq: Int) -> Int:
    # Strip the common successors. Along the claimed equality, transport
    # 0 = 0 to falsehood. The smaller side becomes zero.
    var x = p.n()
    var k = p.n()
    var pred = p.lams([k, p.n()], k)
    var reduced = x
    var zero = p.zero()
    for _ in range(min(a, b)):
        reduced = p.add(REC, reduced, zero, pred)
    var truth = p.eq(zero, zero)
    var q = p.variable(p.prop())
    var falsehood = p.pi(q, q)
    var test = p.add(
        CASE,
        reduced,
        truth if a < b else falsehood,
        falsehood if a < b else truth,
    )
    return p.add(SUBST, p.lam(x, test), eq, p.add(REFL, zero))


def proof(pair: Pair, request: List[Int], output: Int, fused: Bool) -> Terms:
    """Specialize a supposed universal equality at a separating observer."""
    if pair.domain(request) != APPROVED or not (0 <= output < len(request)):
        return Terms()
    var old = pair.sites[pair.sites[pair.before[output]].cast_load]
    var new = pair.sites[pair.after[output]]
    var source = new.fused_load if fused else old.loaded
    var field = new.field if fused else old.stored_field
    var wanted = request[output]
    if source == wanted and field == 1:
        return Terms()

    var p = Terms()
    var nums: List[Int] = [p.zero()]
    for i in range(max(2, pair.inputs)):
        nums.append(p.add(SUCC, nums[i]))
    var row = p.n()
    var v = p.variable(p.pis([p.n(), p.n(), p.n()], p.nat()))
    var left = p.apps(v, [nums[source], row, nums[field]])
    var right = p.apps(v, [nums[wanted], row, nums[1]])
    var claimed = p.variable(p.pis([row, v], p.eq(left, right)))

    var s = p.n()
    var r = p.n()
    var f = p.n()
    var observed: Int
    var a: Int
    var b: Int
    if pair.inputs == 2:
        # On the illustrated input this is exactly the scalar ArgMax result.
        var shifted = r
        for _ in range(4):
            shifted = p.add(SUCC, shifted)
        var index = p.add(CASE, s, r, shifted)
        var score = index
        for _ in range(8):
            score = p.add(SUCC, score)
        observed = p.add(CASE, f, score, index)
        a = 4 * source + 2 + 8 * (1 - field)
        b = 4 * wanted + 2
    elif source != wanted:
        observed = s
        a = source
        b = wanted
    else:
        observed = f
        a = field
        b = 1
    var eq = p.apps(claimed, [nums[2], p.lams([s, r, f], observed)])
    p.roots.append(p.lam(claimed, _absurd(p, a, b, eq)))
    return p^
