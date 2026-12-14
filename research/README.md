# Exploring native formal verification in Mojo and MAX

**Could an inference compiler produce a proof alongside optimized code
and check it before keeping the change?**

Consider a row of scores. The largest score is 10 at column 2. If a
compiler accidentally sends the score to a caller asking for the index,
both values might still fit the type. Even two programs that agree on
10 can both be wrong. In this experiment the caller states the goal
independently, and a small checker written in Mojo evaluates the proof.

This is independent research by Attilio Castano, developed with AI
assistance. The compiler integration is experimental. Modular has not
reviewed or endorsed this work.

## Try it

- **In a browser** · Open [the interactive article](verification/showcase.html)
  from your local checkout. On GitHub, download the raw HTML first.
  The five interactive examples illustrate recorded outcomes offline.
- **In Mojo** · From the repository root, run the following with Mojo
  installed. The first example checks one proof and rejects two
  deliberate mistakes. It needs no model, GPU or MAX build.

```sh
cd research/verification
mojo run -I core -I mathematics first_proof.mojo
```

Read [the example](verification/first_proof.mojo) alongside
[the checker](verification/core/kernel.mojo). For all four applications,
follow the [portable tour](verification/README.md#try-the-ten-minute-tour).
The reference environment was Mojo 1.1.0 on Apple Silicon.

## Follow the evidence

| Question | What to inspect |
| --- | --- |
| Can a parallel reduction find the first rejected draft? | [The proof](verification/mathematics/tree_proof.mojo) establishes maximality given coverage. [The weights](verification/max/decoding/THEORY.md) make the winning index unique. |
| Does fusion preserve the field the caller requested? | [The opt-in pass](../GraphCompiler/tools/mo-opt/CheckedReductionFusion.cpp) runs the existing fuser on a copy. It keeps the new graph only after the [Mojo checks](verification/max/fusion/README.md) succeed. |
| Can the next batch resume at the wrong position? | [The decoding study](verification/max/decoding/README.md) follows a request between batches. A deliberate one-byte edit changes the position while the embedded Mojo stays identical. |
| When can a mixed batch skip a check? | [The results](verification/RESULTS.md) derive a necessary and sufficient condition for five stored values to agree. Whether a scheduler enforces it is a separate question. |

The fusion pass makes a decision inside the compiler. The decoding
reader checks captured programs alongside it. Neither study establishes
correctness of later code generation, GPU execution or a running server.

[What the checker assumes](verification/CORRESPONDENCE.md) ·
[Source and evidence provenance](verification/PROVENANCE.md) ·
[Offline reader edition](verification/PUBLICATION.md) ·
[Recorded measurements](verification/measurements.json) ·
[Run with local MAX](verification/README.md#run-with-local-max)

## Where would you take this?

What should MAX preserve when a request changes batches? Which
optimization would you try if you could establish one missing fact?
A small graph, a counterexample or a more useful specification would
help guide the next experiment.
