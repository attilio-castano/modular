"""Prove completeness of one separating input via an explicit decoder.

This module never sees the supplied tensors or their reduction algorithm.
It must correctly predict the sixteen resulting values for its type to match.
"""

from syntax import CASE, REC, REFL, SUBST, SUCC, Terms


def _decode(mut p: Terms, code: Int, table: List[Int]) -> Int:
    var i = p.n()
    var pred = p.lams([i, p.n()], i)
    var at: List[Int] = [code]
    for j in range(15):
        at.append(p.add(REC, at[j], p.zero(), pred))
    var result = table[15]
    for j in range(15):
        result = p.add(CASE, at[14 - j], table[14 - j], result)
    return result


def proof(minimum: Bool = False) -> Terms:
    """Build a single universal implication using transport through a decoder.
    """
    var p = Terms()
    var n: List[Int] = [p.zero()]
    for i in range(15):
        n.append(p.add(SUCC, n[i]))
    var v = p.variable(p.pis([p.n(), p.n(), p.n()], p.nat()))
    var pred = p.variable(p.pis([p.n(), p.n(), p.n(), p.n()], p.prop()))
    var premises: List[Int] = [pred]
    var cases = List[Int]()
    var table = List[Int](length=16, fill=0)
    for t in range(8):
        for f in range(2):
            var route: List[Int] = [n[t // 4], n[t % 4], n[f]]
            var code = t if f == 1 else (15 - t if minimum else 8 + t)
            table[code] = p.apps(v, route)
            cases.append(p.add(REFL, table[code]))
            route.append(n[code])
            premises.append(p.variable(p.apps(pred, route)))

    var x: List[Int] = [p.n(), p.n(), p.n(), p.n()]
    var y: List[Int] = [p.n(), p.n(), p.n(), p.n()]
    var hx = p.variable(p.pis(premises, p.apps(pred, x)))
    var hy = p.variable(p.pis(premises, p.apps(pred, y)))
    var same = p.variable(p.eq(x[3], y[3]))

    # Eliminate membership twice. For any V the decoder W satisfies
    # V(x) = W(value x) and W(value y) = V(y) by computation on each case.
    var point: List[Int] = [p.n(), p.n(), p.n(), p.n()]
    var value = p.apps(v, [point[0], point[1], point[2]])
    var decoded = _decode(p, point[3], table)
    var left = p.lams(point, p.eq(value, decoded))
    var right = p.lams(point, p.eq(decoded, value))
    var hx_decoded = p.apps(p.app(hx, left), cases)
    var hy_decoded = p.apps(p.app(hy, right), cases)

    # Rewrite the observed code, then the decoded value.
    var actual = p.apps(v, [x[0], x[1], x[2]])
    var z = p.n()
    var rewrite = p.lam(z, p.eq(actual, _decode(p, z, table)))
    var middle = p.add(SUBST, rewrite, same, hx_decoded)
    var conclusion = p.add(SUBST, p.lam(z, p.eq(actual, z)), hy_decoded, middle)
    p.roots.append(
        p.lam(v, p.lams(x, p.lams(y, p.lams([hx, hy, same], conclusion))))
    )
    return p^
