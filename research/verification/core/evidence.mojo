"""A small, versioned text format. Only the verifier supplies the goals."""

from syntax import Terms

comptime MAX_PROOF_WORDS = 1_100_000


def encode(proof: Terms) -> String:
    """Serialize a proposed DAG without executable code or expected types."""
    var text = String("1 ")
    text.write(len(proof.nodes), " ", len(proof.roots))
    for node in proof.nodes:
        text.write(" ", node.tag, " ", node.a, " ", node.b, " ", node.c)
    for root in proof.roots:
        text.write(" ", root)
    return text^


def parse(text: String, limit: Int) raises -> List[Int32]:
    """Read one LF-terminated line of canonical signed 32-bit decimals."""
    var bytes = text.as_bytes()
    var n = len(bytes)
    if n < 2 or n > 12 * limit or bytes[n - 1] != 10:
        raise Error("expected a bounded line ending in LF")
    var words = List[Int32]()
    var i = 0
    while i < n:
        var minus = bytes[i] == 45
        if minus:
            i += 1
        var start = i
        var value = 0
        while i < n and bytes[i] >= 48 and bytes[i] <= 57:
            value = value * 10 + Int(bytes[i]) - 48
            if value > 2147483647 + Int(minus):
                raise Error("word outside signed i32")
            i += 1
        if i == start or (bytes[start] == 48 and (minus or i - start > 1)):
            raise Error("invalid decimal")
        if i >= n or (bytes[i] != 32 and i != n - 1):
            raise Error("invalid separator")
        if len(words) >= limit:
            raise Error("too many words")
        words.append(Int32(-value if minus else value))
        i += 1
    return words^


def unpack(text: String) raises -> Terms:
    """Frame a proof. Node validity, typing and closure belong to the kernel."""
    var w = parse(text, MAX_PROOF_WORDS)
    if len(w) < 3 or w[0] != 1 or w[1] < 1 or w[2] < 1:
        raise Error("unsupported proof format")
    var nodes = Int(w[1])
    var roots = Int(w[2])
    if 3 + 4 * nodes + roots != len(w):
        raise Error("incorrect proof length")
    var p = Terms()
    for i in range(nodes):
        var j = 3 + 4 * i
        _ = p.add(Int(w[j]), Int(w[j + 1]), Int(w[j + 2]), Int(w[j + 3]))
    for i in range(roots):
        p.roots.append(Int(w[3 + 4 * nodes + i]))
    return p^
