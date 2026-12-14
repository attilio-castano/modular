"""The five stores of the generated one-device decision function.

Numbers 0 to 14 name its local registers. 15 and 16 stand for integer
literals 0 and 1. Each side contributes 19 operands and five store sources.
The projection has a fixed instruction sequence with typed variable inputs.
"""

from syntax import Terms, CASE
from logic import advance
import driver

comptime WORDS = 24
comptime FIELDS = 5
comptime POSITION = 4


def validate(code: List[Int]) raises:
    """Require earlier registers of the right type before evaluating a row."""
    if len(code) != 2 * WORDS:
        raise Error("two complete driver programs required")
    # Preconditions for each instruction. A row shows the register numbers
    # allowed in corresponding operand slots. Magic-count equality (r3)
    # and the prefill test (r0) are given by the input bindings.
    var ok: List[List[Int]] = [
        [0, 3],
        [0, 3],
        [0, 3, 4],
        [15, 16],
        [5],
        [5, 6],
        [15, 16],
        [5, 6, 8],
        [0, 3, 4],
        [7, 9],
        [7, 9],
        [0, 3, 4],
        [7, 9, 10],
        [7, 9, 10],
        [0, 3, 4],
        [15, 16],
        [5, 6, 8],
        [7, 9, 10, 11, 13],
        [7, 9, 10, 11, 13],
        # Each store can only use the registers already defined at that point.
        [0],
        [5, 6],
        [7, 9, 10, 11],
        [5, 6, 8, 12],
        [7, 9, 10, 11, 13, 14],
    ]
    for i in range(len(code)):
        if code[i] not in ok[i % WORDS]:
            raise Error("type or dependency mismatch in decision function")


def stores(
    mut t: Terms,
    code: List[Int],
    side: Int,
    steps: Int,
    dummy: Int,
    raw: Int,
    prompt: Int,
    prior: Int,
) -> List[Int]:
    """Interpret Or, Select, Add and a representable cast in SSA order."""
    var start = side * WORDS
    var r = List[Int](length=17, fill=t.zero())
    r[0] = t.add(CASE, steps, t.one(), t.zero())
    r[3] = dummy
    r[5] = raw
    r[7] = prompt
    r[13] = prior
    r[16] = t.one()

    r[4] = t.add(CASE, r[code[start + 0]], r[code[start + 1]], t.one())
    r[6] = t.add(
        CASE, r[code[start + 2]], r[code[start + 4]], r[code[start + 3]]
    )
    r[8] = advance(t, r[code[start + 5]], r[code[start + 6]])
    r[9] = r[code[start + 7]]
    r[10] = t.add(
        CASE, r[code[start + 8]], r[code[start + 10]], r[code[start + 9]]
    )
    r[11] = t.add(
        CASE, r[code[start + 11]], r[code[start + 13]], r[code[start + 12]]
    )
    r[12] = t.add(
        CASE, r[code[start + 14]], r[code[start + 16]], r[code[start + 15]]
    )
    r[14] = advance(t, r[code[start + 17]], r[code[start + 18]])
    return [
        r[code[start + 19]],
        r[code[start + 20]],
        r[code[start + 21]],
        r[code[start + 22]],
        r[code[start + 23]],
    ]


def expected(
    mut t: Terms, steps: Int, dummy: Int, raw: Int, prompt: Int, prior: Int
) -> List[Int]:
    var committed = driver.commit(t, steps, dummy, raw, prompt)
    return [
        t.add(CASE, steps, t.one(), t.zero()),
        driver.accepted(t, steps, dummy, raw),
        committed,
        driver.gather(t, steps, dummy, t.zero(), raw),
        advance(t, prior, committed),
    ]


def required(mut t: Terms, code: List[Int], position_side: Int = -1):
    """Compare every store against the caller for arbitrary raw results."""
    for side in range(2):
        var steps = t.n()
        var d = t.n()
        var k = t.n()
        var q = t.n()
        var pos = t.n()
        var actual = stores(t, code, side, steps, d, k, q, pos)
        var wanted = expected(t, steps, d, k, q, pos)
        for j in range(FIELDS):
            if position_side != -1 and (side != position_side or j != POSITION):
                continue
            t.roots.append(
                t.pis([steps, d, k, q, pos], t.eq(actual[j], wanted[j]))
            )


def decode_laws(
    mut t: Terms,
    code: List[Int],
    side: Int,
    n: Int,
    b: Int,
    drafts: Int,
    target: Int,
    raw: Int,
    step: Int,
    prior: Int,
    flag: Int,
) -> List[Int]:
    """What is committed on a one-token decode even if its flag is ambiguous?"""
    from logic import le, remaining, succ
    import budget
    import response

    var output = stores(t, code, side, succ(t, step), flag, raw, t.one(), prior)
    var count = output[1]
    var length = output[2]
    var index = output[3]
    var token = t.add(
        CASE, remaining(t, n, index), t.app(target, n), t.app(target, index)
    )
    var prefix = budget.fact(
        t, budget.SEQUENCE, n, b, drafts, target, count, token
    )
    return [
        le(t, count, b),
        prefix,
        t.eq(length, succ(t, count)),
        t.eq(output[POSITION], advance(t, prior, succ(t, count))),
        response.prefix(t, count, drafts, token, target),
    ]
