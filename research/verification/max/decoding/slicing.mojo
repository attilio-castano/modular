"""Remove dead construction steps on the producer side only."""

from syntax import Terms


def take(mut roots: List[Int], p: Terms, start: Int):
    """Remember the conclusions produced by one named construction."""
    for i in range(start, len(p.roots)):
        roots.append(p.roots[i])


def compact(p: Terms) raises -> Terms:
    """Restrict a proof to its roots' ancestors, retaining sharing and binders.

    Edges, even those of USE, refer to earlier nodes. Preserve that order
    and remap variable identities in one pass after marking dependencies.
    The kernel still checks every node of the submitted graph.
    """
    var index = List[Int](length=len(p.nodes) + 1, fill=-1)
    # Reserve slot zero so the unused edge -1 maps to -1.
    for root in p.roots:
        if root < 0 or root >= len(p.nodes):
            raise Error("unknown conclusion")
        index[1 + root] = 0
    for i in range(len(p.nodes) - 1, -1, -1):
        if index[i + 1] < 0:
            continue
        var n = p.nodes[i]
        for edge in [n.a, n.b, n.c]:
            if edge < -1 or edge >= i:
                raise Error("invalid proof edge")
            if edge >= 0:
                index[1 + edge] = 0
    var result = Terms()
    for i in range(len(p.nodes)):
        if index[i + 1] >= 0:
            var n = p.nodes[i]
            index[1 + i] = result.add(
                n.tag, index[1 + n.a], index[1 + n.b], index[1 + n.c]
            )
    for root in p.roots:
        result.roots.append(index[1 + root])
    return result^
