"""Model the driver's successful value path using natural-valued encodings.

Zero means false, every successor means true. A recovery stream is
defined everywhere, observed only below mask width n. The effective
step count can be zero even when a packed export binds a full row.
"""

from syntax import Terms, CASE
from logic import advance, remaining, succ

comptime COUNT = 0
comptime TOKEN = 1
comptime COMMIT = 2
comptime POSITION = 3


def accepted(mut t: Terms, steps: Int, dummy: Int, k: Int) -> Int:
    # no_proposals = is_prefill | is_dummy_draft
    var absent = t.add(CASE, steps, t.one(), dummy)
    return t.add(CASE, absent, k, t.zero())


def gather(mut t: Terms, steps: Int, dummy: Int, amd: Int, k: Int) -> Int:
    """The AMD path omits the conditional at index zero."""
    var a = accepted(t, steps, dummy, k)
    return t.add(CASE, amd, t.add(CASE, steps, t.zero(), a), a)


def commit(mut t: Terms, steps: Int, dummy: Int, k: Int, prompt: Int) -> Int:
    var real = succ(t, accepted(t, steps, dummy, k))
    return t.add(CASE, steps, prompt, t.add(CASE, dummy, real, prompt))


def observe(
    mut t: Terms,
    field: Int,
    n: Int,
    steps: Int,
    dummy: Int,
    amd: Int,
    k: Int,
    recovery: Int,
    bonus: Int,
    prompt: Int,
    pos: Int,
) -> Int:
    """Actual piecewise expressions, including concat followed by gather."""
    if field == COUNT:
        return accepted(t, steps, dummy, k)
    if field == TOKEN:
        var index = gather(t, steps, dummy, amd, k)
        return t.add(
            CASE, remaining(t, n, index), bonus, t.app(recovery, index)
        )
    var c = commit(t, steps, dummy, k, prompt)
    if field == COMMIT:
        return c
    return advance(t, pos, c)
