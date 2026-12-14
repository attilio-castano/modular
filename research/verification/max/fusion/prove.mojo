"""Untrusted proposal. Knows nothing of the goal builder or kernel."""

from syntax import Terms
from logic import succ
from deduction import refl
from model import APPROVED, Pair


def _image(mut p: Terms, numbers: List[Int], edges: List[Int], k: Int):
    # Supply a whole image in one application. On a missing preimage
    # the fallback still gives a typed proof, but for a different image.
    var positions = List[Int](length=k, fill=0)
    var pred = p.variable(p.pi(p.n(), p.prop()))
    var result = p.variable(p.prop())
    var assumptions = List[Int]()
    for j in range(len(edges)):
        positions[edges[j]] = j
        assumptions.append(p.variable(p.app(pred, numbers[edges[j]])))
    var image = List[Int]()
    var witnesses = List[Int]()
    for position in positions:
        image.append(p.variable(p.app(pred, numbers[edges[position]])))
        witnesses.append(assumptions[position])
    var consume = p.variable(p.pis(image, result))
    var body = p.lams(assumptions, p.apps(consume, witnesses))
    p.roots.append(p.lams([pred, result, consume], body))


def propose(pair: Pair, request: List[Int]) -> Terms:
    """Propose reflexivity at the request and witnesses for all three images."""
    if pair.domain(request) != APPROVED:
        return Terms()
    var p = Terms()
    var count = len(pair.before)
    var k = len(pair.sites)
    var num: List[Int] = [p.zero()]
    for i in range(max(count, pair.inputs)):
        num.append(succ(p, num[i]))
    for value in [pair.inputs, k, count, pair.score]:
        p.roots.append(refl(p, num[value]))

    var producers = List[Int]()
    for s in pair.sites:
        producers.append(s.producer)
        for v in [s.producer, s.original, 0, 1, s.fused, 1, 0, 1]:
            p.roots.append(refl(p, num[v]))

    # Do not follow either graph to guess what the caller asked for.
    var row = p.n()
    var read_value = p.variable(p.pis([p.n(), p.n(), p.n()], p.nat()))
    for source in request:
        var term = p.apps(read_value, [num[source], row, num[1]])
        var proof = p.lams([row, read_value], refl(p, term))
        p.roots.append(proof)
        p.roots.append(proof)

    _image(p, num, pair.before, k)
    _image(p, num, producers, k)
    _image(p, num, pair.after, k)
    return p^
