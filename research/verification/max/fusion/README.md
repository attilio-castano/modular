# Did fusion keep the index?

Take two tensors A and B. Ask MAX for the ArgMax **index** in each row,
in the order **A, B, A**. When both score and index are signed 32-bit
integers, a compiler can pass either one to a widening cast. Both choices
type-check. Which choice satisfies the caller?

This experiment uses a real MAX reduction fuser and a small proof checker
written in Mojo. In an opt-in compiler pass, the fuser rewrites a private
copy of a graph. A native Mojo library constructs and checks evidence
about the two sets of output routes. Only acceptance publishes the copy.
The same compiler invocation can then emit CPU Mojo source alongside
the evidence. The proof ends at the typed MAP projection, **before**
the later lowering steps.

[Try the fusion experiment](../../showcase.html#fusion) · [Read the mathematics](THEORY.md) ·
[Inspect the evidence](examples) · [Check the limits](TRUST.md)

## How a plausible index can be wrong

Look at output 0, row 2. The sixteen scores are zero except for **10**
in column **2**. The value 10 itself looks like a legal column number.
Here are the values in the scalar model for that row.

| Experiment | Caller | Original | Fused | Evidence |
| --- | ---: | ---: | ---: | --- |
| Captured fusion | 2 | 2 | 2 | All 29 judgments check |
| Redirect the fused cast | 2 | 2 | 10 | Refutation of the fused equation |
| Store the score and fuse consistently | 2 | 10 | 10 | Refutations of both equations |
| Renumber fused sites and compensate at every use | 2 | 2 | 2 | A new proof checks |

The score cases are deliberate edits. They illustrate a class of
mistakes, without claiming a defect in ordinary MAX. The second row
edits the projected candidate. For the third row the actual compiler
fuses an edited integer input. The checked pass refuses to publish it.

There is a second reason to look at the graph. In three accepted
compilations we found [identical CPU Mojo source](tests/emission.py) behind
different output tuples. Inspecting the kernel alone cannot tell us
which result the caller receives.

## Check evidence without the producer

The request, graph and proof are separate files. The verifier reconstructs
the required propositions and checks the submitted terms. These commands
work from this directory.

```sh
mojo run -I ../../core -I .. replay.mojo \
  examples/si32.graph examples/aba.request examples/si32.proof

mojo run -I ../../core -I .. replay.mojo --refute candidate 0 \
  examples/both-score.graph examples/aba.request examples/both-score.refutation
```

Try `examples/abb.request` in the first command. The original graph returns
A at position 2, while this caller wants B. In the second command try
output 1. That position is correct, so the proposed refutation fails.

## Try the whole transaction

Run the [compiler experiment](../../README.md#run-with-local-max).
The [live tests](tests/live.py) check the pass trace and replay the captured
terms. The [finite oracle](tests/compare.py) separately enumerates
two-input, two-site, three-output pairs and requests. Of 32,768 cases,
1,088 produce the right observable values and 192 also use every site.
Coverage is a separate structural requirement. See the
[coverage proof](THEORY.md#proving-that-coverage-is-independent).
