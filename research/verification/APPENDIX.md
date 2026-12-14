# What exactly did the Mojo checker prove?

Start with [the one-step proof](first_proof.mojo) or follow the four
experiments in [the native tour](demo.mojo). The filenames below refer
to the unpacked bundle. The [interactive page](showcase.html) illustrates
the arithmetic and displays recorded decisions. Only the Mojo programs
check derivations.

## 1. Which width belongs to the previous batch?

For a carried request, let `p` be its logical position before a one-token
decode. The host reserves a place for that token and `n` more for the
proposals under verification. The target accepts `k` proposals. The
correct next position is `x = p + 1 + k`. A later operation adjusts the
reservation by `k − u`, where `u` comes from a tensor shape.

The proof uses an equation over naturals. This avoids accidentally
turning a negative correction into a saturating subtraction.

```text
              x + u = (p + 1 + n) + k
    (p + 1 + k) + u = (p + 1 + k) + n
                  u = n
```

Both directions matter. Swapping the two increments shows that the
previous width works. Cancellation shows that any solution for the
desired position uses that width. With the width fixed, cancellation
also makes the position unique. The small example applies predecessor
to an equality of successors. In `increment_proof.mojo`, induction lifts
that step to arbitrary shared increments. `handoff_proof.mojo` uses the
result to reason about the stored position.

For `p = 578, n = 7, k = 1` the reservation is 586. The next module can
read three different dimensions in the reviewed one-device interface.

| Caller operand | Width in this example | Updated position | Universal claim |
| --- | ---: | ---: | --- |
| `%arg13` previous verified drafts | 7 | 580 | Verified |
| `%arg12` previous generated drafts | 8 | 579 | Refuted |
| `%arg10` current drafts | 4 | 583 | Refuted |

The two refutations instantiate the equation at **p = 0** with the same
widths and accepted count. Translating every position by 578 makes the
effect easier to see. If the three widths happen to coincide, even the
edited programs give 580 for this example. The refutations concern
arbitrary width changes. A scheduler that guaranteed equal widths would
permit a different contract.

The one-byte edit changes `13` to `12` in a single call in `previous.mlir`.
The embedded Mojo stays byte-identical. The separately captured
`generated.mlir` also differs in location references. In the complete
tour, `native_block.mojo` follows both bindings from the shape read into
the update. These are deliberate controls. The original code reads the
previous verification width.

## 2. How do we know the accepted count?

Append a true sentinel to a rejection mask of length `n`. At columns
`0 ≤ i ≤ n` give each rejection weight `n + 1 − i` and each other bit
weight zero. For example, with rejections at 1 and 5 the scores are

```text
column   0  1  2  3  4  5  6  end
score    0  7  0  0  0  3  0   1
```

The first rejection is the unique maximizer. Earlier scores are zero
and later scores are strictly smaller. If all proposals match, the
sentinel wins at `n`, including when `n = 0`. A forward scan therefore
returns the same **index**.

In `tree_proof.mojo` the invariant is that the winner is a valid index
and dominates every visited score. A leaf has the property. A comparison
preserves it on the union of the two visited sets. Coverage gives global
maximality, even with duplicate visits, reassociation and either winner
on a tie. The particular weights then give uniqueness. Without coverage
a single leaf at column zero on scores `[0, 1]` suffices to refute the
general claim. Actual device coverage remains an assumption.

## 3. Could both programs agree and still be wrong?

Yes. The separate MAP experiment uses a typed projection of a small
reduction and widening pattern over 4 × 16 inputs. Let `V(s,r,f)`
denote a row observation on input `s`, row `r` and field `f`, including
the common widening. Zero selects the score and one the index.
For each output `j` on **each** side, `obligations.mojo` asks for

```text
∀ r V, V(actual_source[j], r, actual_field[j]) = V(request[j], r, 1).
```

The caller supplies `request`. Quantifying over `V` prevents an accidental
equality of numerical results from justifying a different route. A row
with maximum 10 at column 2 makes this visible. Both are legal indices.
There are separate obligations for wiring and coverage of the reduction,
cast and store sites. The theorem assumes a common interpretation of
the row operation. It leaves floating-point behavior and tie policies
to that interpretation.

## 4. What would justify dropping a select?

Consider edit 12 in the complete bundle. Write `q` for the number of
prompt tokens in this chunk. A batch can be decoding while one of its
rows has no proposals. The accepted count for that row is clamped to
zero. The original commit rule uses `q`. The shortcut uses `0 + 1`.

| Branch | Original commit | Edited commit | Condition for all five stores |
| --- | --- | --- | --- |
| Zero steps | q | q | Always |
| Positive steps, proposals present | k + 1 | k + 1 | Always |
| Positive steps, proposals absent | q | 1 | Exactly q = 1 |

The five stores are prefill, accepted count, committed length, gather
index and logical position. For each branch `inspect_store.mojo` asks
for five equalities, adding the premise `q = 1` only in the last branch.
A sixteenth judgment proves necessity there. Equality of commit lengths
alone implies `q = 1`. A chunk of length three starting at five gives a
counterexample to the unrestricted commit claim. The two positions are
eight and six. The guard says what an upstream analysis would need to
establish. The experiment does not establish that a scheduler does so.

## Where the evidence ends

* **Proof checking.** A reader constructs ordered goals from the programs
  and the independent caller request. An untrusted producer proposes terms.
  `kernel.mojo` checks closure, types and equality by computation. To
  refute a selected proposition `P`, it checks a derivation of
  `P → (∀ Q : Prop, Q)`. Invalid evidence, an unsupported program and
  exhausted resources each leave the proposition undecided.
* **From bytes to statements.** The MAP pass extracts typed facts before
  the candidate leaves a private clone. Portable replay starts at those
  facts. The complete decoding reader parses specific pre-JIT modules,
  interprets selected operands and checks fingerprints for fixed parts.
  A digest identifies bytes. The meaning assigned to them still requires
  review. The projection-only bundle starts after this parsing step.
* **Use of a decision.** The opt-in MAP pass controls whether compilation
  continues with the candidate. The separate decoding reader emits only
  the checked scan bytes after a full handoff proof. A caller must use
  those bytes with the same next module and bindings. These experiments
  exercise different compiler boundaries.
* **Trust.** Assume the calculus, checker implementation, Mojo toolchain,
  reader, goal construction and caller intent. Also assume successful
  primitive execution, representable arithmetic, shared greedy choices,
  the stated host reservation and a unique carried-row mapping. CPU
  comparisons and mutation tests can expose errors in these assumptions.
  Backend correctness, GPU execution and physical KV storage remain open.
