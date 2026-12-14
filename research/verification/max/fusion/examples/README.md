# A, B, A

The two positive examples are typed projections and actual proposed proof
graphs from local invocations of the checked reduction fuser. Each call uses
the corresponding compact MAP module from the live optimizer.
[Five reference digests](map.json) pin its narrowed, pre-fusion and
post-fusion bytes.
See the [current compiler run](../../../measurements.json).
Inputs are the same for both calls except for the score type.

With Mojo 1.1.0 available, run the verifier from `research/verification/max/fusion`.

```sh
mojo run -I ../../core -I .. replay.mojo \
  examples/si32.graph examples/aba.request examples/si32.proof
```

Try substituting `examples/f32.proof` on the same graph. The verifier
must exit with failure even though both graphs observe the same routes.
A proof mismatch on its own gives no counterexample. In this case the
proof was for another score tag.

The alternate `abb.request` changes just the last source. For these very
same graphs it breaks both observations at position 2. The live suite
checks admission again with the graph uses changed to A, B, B.

## A refutation from a failed transaction

In a disposable copy of the integer input, the first ArgMax now stores
`acc_values` and its owners have been exchanged. The ordinary fuser forwards
the score with matching metadata. Both programs give the same wrong answer
for the caller's request. This is a controlled edit. The checked pass
rolled back and emitted no approval. It produced the same refutation twice,
once per side. Replay it explicitly against either side.

```sh
mojo run -I ../../core -I .. replay.mojo --refute candidate 0 \
  examples/both-score.graph examples/aba.request examples/both-score.refutation
```

The result is `REFUTED candidate output 0`. Change `candidate` to `original`
to check the other side. Change the output to 1 or use `si32.graph` and
the refutation must fail. The output number is zero based. A successful
refutation invocation never accepts a rewrite.

## Three inputs to the verifier

All files contain one LF-terminated line of decimal signed i32 words,
separated by single spaces. The proof file supplies no goal.

* `.graph` is the optimizer's v3 vector. The header is input count I,
  site count K, output count S and score tag (0 f32, 1 si32). Each
  ordinal contributes thirteen words in [Site](../model.mojo) order.
  These are the original source, load, field, score owner and index owner,
  the cast producer and load, then the fused source, load, field,
  forwarding field, direct slot and call slot. Finally come S original
  and S candidate references. The numbering of each kind is independent.
* `.request` is supplied separately by the caller. Entry j gives the
  requested graph input for output j. Every requested field is the index.
* `.proof` and `.refutation` start with format version 1, node count N and root count R.
  Each of N nodes consists of a [tag and three operands](../../../core/syntax.mojo).
  Unused operands are −1. R ordered root indices complete the file.
  An ordinary proof graph is data. The [replayer](../replay.mojo) does
  not import the proof producer. The kernel checks all nodes, including
  nodes unreachable from roots.

This verifies the submitted terms against the supplied typed projection
and request. Offline replay alone cannot establish the origin of either
file or the association of the projection with MLIR. That association is
tested separately with the live compiler. Only use trusted local shared
libraries with the optimizer.
