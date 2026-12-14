# From the first mismatch to the next batch

The unit of reasoning is one logical row. The inputs can be arbitrary
natural-valued functions. The implementation in [logic.mojo](../../mathematics/logic.mojo)
represents false by zero and true by a successor. A row is a function on
all naturals. We make observations only on its specified finite interval.
This avoids a dependent array library and leaves a real obligation to
justify each index.

[The goals](contracts.mojo) and [the proposed proofs](construct.mojo)
are built by separate programs. The checker can run without the second.

## 1. A reduction with a unique answer

Take a mask `m` of length `n`. Let `k` be the length of its initial
run of zeroes. It is `n` if every draft survives. Define a score for
every column through the sentinel.

```text
              0          if i < n and m(i) = 0
score(i) =    n + 1 − i  if i < n and m(i) ≠ 0
              1          if i = n
```

**Theorem.** The forward scan returns `k`. For every `i ≤ n`, either
`i = k` or `score(i) < score(k)`. Consequently every valid maximizing
index is the scan result.

Here is the essential argument. Every earlier position scores zero.
The winner scores at least one, even for the empty row. Every later
position has a strictly smaller coefficient. That last inequality
applies even when multiple proposals are rejected. No tie rule for
the winner is needed.

The [checked proof](extremum.mojo) uses induction on length and the head
bit, with separate [bounds](bounds.mojo). The [scan](rejection.mojo)
is defined by a different recursion. It steps forward through the
original row and returns a fixed default on exhaustion. Its
[loop invariant](scan_proof.mojo) is

```text
default = offset + n
∀ j, m(offset + j) = suffix(j)
⇒ forward(n, m, offset, default) = offset + first(n, suffix).
```

The recursive call increments the offset, shortens the suffix and keeps
the same default. Pointwise alignment is enough. The proof does not
need function extensionality.

**Connecting the score to the graph.** The verifier rebuilds the
score from [the driver projection](projection.mojo). For symbolic width,
MAX emits a signed range with start `n + 1`, exclusive stop zero and
step `−1`. For `i ≤ n`, truncated subtraction obeys
`(n + 1) ∸ i = 1 + (n ∸ i)`. The [range proof](range_proof.mojo)
derives pointwise equality and transports maximality in both directions.
This includes a runtime width of zero. The program reader here targets
the symbolic range. Static lookup tables and folded constants fall
outside its scope.

## 2. What can parallelism change?

[The reduction relation](../../mathematics/schedule.mojo) describes a tree by its induction
principle. A state contains a predicate `S` on visited columns and
a surviving index `j`. For any property `P(S,j)`, require the following
three introduction rules.

* A valid singleton `{i}` returns `i`.
* Two trees may return the left index when its score is at least the
  right score. Their covered set is the union.
* They may analogously return the right index.

A tree inhabits every property closed under those rules. This encoding
allows arbitrary association, column order, duplicates and either choice
on an intermediate tie. It keeps an index paired with its score.

[Instantiate the property](../../mathematics/tree_proof.mojo) first with validity of the
winner, then with the upper bound on all visited scores. Coverage of
`0…n` yields global maximality. Section 1 identifies the index. This
works for every legal tree, without enumerating schedules.

[Two extra judgments](../../mathematics/tree_examples.mojo) prevent a vacuous reading.
For every length and natural score function, a covered tree exists.
If coverage is dropped, a single leaf at 0 on scores `[0, 1]` defeats
the global claim. Whether a GPU really covers each column and preserves
the value-index pair is an execution assumption.

## 3. A caller needs more than equality

Two incorrect programs can agree. The active block reader requires
one source, slot zero, on both sides and an independent request for
that source. For every row the [obligations](contracts.mojo) compare
the weighted result and forward loop with the caller's scan. In the
[separate fusion example](../fusion/README.md), the caller requests
three outputs and the input order becomes observable.

Let `s` be the logical step count, `d` the no-proposal flag, `q` the
prompt length, `p` the prior logical position and `k` the raw answer.
A packed export can have physical width `n > 0` and `s = 0`.

```text
a = 0 if s = 0 or d, else k
j = 0 if s = 0, else a
c = q if s = 0 or d, else a + 1
token = (recovery ++ [bonus])[j]
position = p + c
```

The direct gather takes `j = a`. The first equation makes this equivalent.
When `n = 0` the only token is the bonus. With positive physical width,
index zero reads recovery even during prefill.

The verifier evaluates a [typed program](effects.mojo) for each driver,
including Or, Select, Add, a representable cast and the sources of
the five outputs. It checks prefill, accepted count, commit length,
gather index and position separately, for **arbitrary raw results**.
This catches even a common incorrect add. Separately checked [capacity laws](outcomes.mojo)
bound the gather under `k ≤ n`, and the commit by either `q` or
`n + 1`. A prior position with that much room also holds the update.
A representable index alone does not guarantee space for the bonus.

## 4. A whole prefix and an honest progress claim

Assume a common greedy target sequence `y[0…n]`, including the bonus
at `n`. Let `x` be the proposed tokens and `b` the optional verification
budget. Compare `x[i]` with `y[i]` for `i < b`. At and beyond the budget
compare an out-of-vocabulary placeholder with the target. In the
[logical encoding](budget.mojo), an ID `v ≥ 0` becomes `v + 1` and
the placeholder `−1` becomes zero.

The [proof](budget_proof.mojo) shows `k ≤ b`, agreement at every index
before `k`, and disagreement at `k` if it lies strictly inside both
limits. Recovery supplies `y[k]` for `k < n`, the bonus supplies `y[n]`.
So the proposals up to `k` followed by that token give exactly
`y[0…k]`. A legal token as placeholder breaks the budget law. Take
`n = 1`, `b = 0`, placeholder and target both zero.

[The composed driver proof](effect_proof.mojo) uses the actual stored
count `a` and gather. On a one-token decode, for either value of `d`,
the observed sequence equals `y[0…a]`, the commit is `a + 1`, and the
position is `p + a + 1`. If the flag suppresses a genuine proposal, the
sequence may be shorter. It is still a target prefix.

[The collision theorem](marker.mojo) takes any legal marker `m` and
positive width. For a fully matching row of `m`s, counting equal tokens
finds `n` hits. The scan gives `n`, but the inferred absence flag gives
zero accepted. An explicit real-row flag permits `n` accepted. No
token-only classifier can flag the padding row while accepting every
genuine row if that very vector is legal. The contradiction follows by
instantiating the universal real-row hypothesis on the padding vector.
The proof establishes possibility, without assigning a frequency.

[Response truncation](response.mojo) takes `1 + r` available slots and
the zero-based first stop `e`, or a value past the end. Its recursive
last index is the greatest lower bound of `a, r, e`. Restricting the
already constructed sequence preserves the prefix. Clipping the count
first while retaining the old bonus can change the final token.

## 5. A proof across two batches

Consider a carried, active one-token decode. Let `n` be the **previous**
verification width, `w` the width verified next and `g` the number
generated for that next verification. The host optimistically counted
all `n` drafts. The graph adds a signed delta `a − u` based on a width
operand `u`. Which choice agrees with the block position?

```text
O = p + 1 + n        optimistic host length
E = p + 1 + a        block position
x + u = O + a        balance after applying the signed adjustment
```

This formulation over naturals preserves the exact integer equation
without turning a negative delta into zero. It assumes exact machine
operations and a representable result.

The [handoff theorem](handoff.mojo) gives a necessary and sufficient
condition. Interchanging the two increments proves `E + n = O + a`.
If `E + u = O + a`, left cancellation gives `u = n`. If
`x + n = O + a`, right cancellation gives `x = E`. Both cancellations
are [proved by induction](handoff_proof.mojo). The application
to each driver uses its earlier position theorem to show that the
**stored** position solves the extracted equation uniquely.

This proves equality of values. A different tensor could also work if
a caller guaranteed equal dimensions. With independent widths,
`n = 7, w = 4, g = 8, a = 1` refutes both substitutions. A fixed-width
test misses both. The row correspondence and optimistic
staging rule are premises.

## 6. The request moves to another row

[The scatter model](../../mathematics/scatter.mojo) looks at a single destination during a
finite stream of updates. Let `t(i)` be zero on a miss and `1 + s` on a
write from source `s`. For a payload vector `v` initialize the cell to a
seed. At update `i` retain the old value on a miss and overwrite it with
`v[s]` on a hit.

[Induction on the number of updates](../../mathematics/scatter_proof.mojo) gives two
results. If every update misses, the seed survives. If there is a
witnessed write from source `s` and every write names `s`, the result
is `v[s]`. In the induction step, a final hit solves the equation
immediately. A miss forces the witness into the earlier prefix.
Thus any two such streams agree, even with different lengths, orders
and repeated writes from that source. Dropping the agreement condition
is refuted by writing values 0 and 1 to the same cell in opposite orders.

The graph scatters signed differences. The chosen width `u` is common
to the batch, so encode every difference by adding `u`. The initial
zero adjustment is represented by `u`, and an update `a − u` by the
accepted count `a`. This is valid for overwrite semantics. An unmapped
row keeps its staged length. On a carried row, link `v[s]` to the actual
driver count. Substituting the delivered value into section 5 proves both
existence and uniqueness again, this time for the adjusted row after the
scatter. Both sides use their own count and position expressions.

A partial one-to-one request map suffices. The proof does not establish
that a scheduler constructs this map, that negative indices are skipped
correctly, or that concurrent hardware writes refine a serial order.

## Reading a proof receipt

[Five separate claims](../../CORRESPONDENCE.md) choose different public
conclusions. A handoff includes the count, tokens, driver and next-batch
update. Marker provenance remains independent. Intermediate lemmas
are checked inside the proof. A refutation has one root, the negation
of a specified proposition. A failed positive check alone establishes
no such negation.
