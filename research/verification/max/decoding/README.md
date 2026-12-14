# Which drafts can MAX keep?

MAX can count accepted drafts by taking the index of the largest weighted
rejection, or by stopping at the first rejection. The same count selects
a token, advances a draft block and later corrects the optimistic cache
length of a request that moved to another batch.

**Can a compiler change the algorithm and give a second program enough
evidence to check those decisions?** For one small part of MAX, yes.
A native Mojo program checks proof terms against obligations it reconstructs
from the actual pre-JIT modules and a separate request. It can release the
exact candidate bytes on success. The prototype runs locally alongside
the compiler. Ordinary MAX compilation and inference are unchanged.

[Try the handoff experiment](../../showcase.html#handoff) · [Mathematics](THEORY.md) ·
[What is trusted](TRUST.md) · [Results and consequences for MAX](../../RESULTS.md)

## Start with a failure

Suppose a draft model proposes seven tokens. The target rejects proposals
1 and 5, numbering from zero. Append a final true bit so that even a
perfect match has a winner.

```text
column      0   1   2   3   4   5   6   end
rejected    0   1   0   0   0   1   0    1
weight      8   7   6   5   4   3   2    1
score       0   7   0   0   0   3   0    1
```

Returning the winning **score** would give 7. That fits the result type
and passes the bounds check. The winning **index** is 1. The following
CPU test supplies distinct recovery and bonus IDs to expose the effect
on a one-token decode.

| Synthetic CPU row | Accepted | Next token ID | Commit | Position from 578 |
|---|---:|---:|---:|---:|
| MAX weighted index or scan | 1 | 339 | 2 | 580 |
| Deliberate score edit | 7 | 100034 | 8 | 586 |

A separate greedy test uses the same mask and prior position, this
time with logits. Follow the request into a new batch. The host
temporarily counted all seven drafts, so its cache length is 586.
The graph adds one accepted draft and subtracts the **previously
verified** seven, recovering 580.
A second deliberate edit subtracts the eight drafts generated for the
next step. It yields 579 with **identical embedded Mojo**. The caller
passed the wrong tensor to a shape reader. Testing only fixed widths
would hide this error.

These are deliberate edits. The checkout's ordinary greedy driver
raises another question. What if the new proposals start with
`42, 127, 128, 129` and the target starts with `42, 88`? The moved
request begins at 580.
In the [next CPU decision](test_driver_cpu.py), **both widths give a raw
count of one**.

| Visible drafts | Source of the absence flag | Tokens before stopping | New position |
|---|---|---|---:|
| `[42]` | MAX token test | `[42]` | 581 |
| `[42, 127, 128, 129]` | MAX token test | `[42, 88]` | 582 |
| `[42]` | Experimental carried Boolean | `[42, 88]` | 582 |

The one-token row looks exactly like padding. Both responses respect
the target prefix. Only the longer one uses the available match.
A certificate for **correct tokens** can leave **progress** undecided.

There is a second consumer of the same information. In the six-row
example, giving the driver the missing fact recovers the second token.
The host still counts zero first-draft matches in four verifications.
Giving both the same fact yields one in five. See the [recorded CPU observations](../../measurements.json).

## Check the claim

[Run the compiler experiment](../../README.md#run-with-local-max) and
[replay its proofs](../../PORTABLE.md) with the standalone reader.
The [block driver](../../../../max/python/max/pipelines/speculative/block_driver.py#L1749)
also commits prompt chunks for rows without drafts. In a batch with
drafts, substituting one for the prompt length is sound precisely when
all such rows have prompt length one in the modeled change. The
[derivation and CPU test](../../CORRESPONDENCE.md#why-a-batch-with-drafts-still-needs-the-no-proposal-check)
distinguish that condition from ordinary prefix correctness.
