# Replay the proofs in Mojo

Open [the interactive article](showcase.html) to try the five examples
without installing anything. The browser illustrates recorded outcomes.
To check the arguments yourself, unpack the ZIP, open a terminal in
`native-max/` and use an installed Mojo toolchain.

```sh
mojo run first_proof.mojo
mojo run demo.mojo
```

The first invocation compiles a small program. The tour compiles a larger
one. Both run on the host CPU. You need no GPU, model, MAX build or
external prover. The reference environment was Mojo 1.1.0 on Apple
Silicon. Linux replay remains untested.

## What should happen?

In [the first proof](first_proof.mojo), look for `VERIFIED`, `MISMATCH`
and `INVALID`. The last two are deliberate. Repeating a premise proves
the wrong conclusion. Leaving the variables free loses the assumptions.

[The tour](demo.mojo) should finish successfully after four experiments.

1. **The next batch.** One accepted draft and one target token advance
   the request from 578 to 580. Two deliberately wrong widths give 579
   and 583. A successful refutation means the checker verified a
   counterexample to the proposed rule.
2. **The reduction.** A tree that covers every column returns a
   maximum. Ties are allowed. Dropping a column breaks the general
   guarantee.
3. **Fusion.** The caller requests an index. Two graphs can agree on
   the score instead. Challenging the graphs with the caller's request
   exposes the mistake.
4. **The mixed batch.** A shortcut commits one token where a prompt
   chunk requires three. The checker establishes the extra condition
   that makes all five modeled stores agree. That conditional proof
   cannot authorize a complete handoff.

## Challenge the evidence

Run the independent reader twice on the recorded inputs.

```sh
mojo run replay.mojo examples/si32.graph examples/aba.request examples/si32.proof
mojo run replay.mojo --refute candidate 0 examples/both-score.graph examples/aba.request examples/both-score.refutation
```

Expect `ACCEPTED 29` and `REFUTED candidate output 0`. Now change the
second command from `candidate 0` to `candidate 1`. The same evidence
should fail for a different output.

## What this download covers

The `mode` file says `projections`. The reader starts with recorded
graph descriptions and explicit choices of width. It does not repeat
compiler extraction, run the live pass or replay all 150 edits. The
[mathematical appendix](APPENDIX.md) explains the assumptions behind
each claim. The compiler backend and GPU remain outside the proofs.

To check the extracted files against their manifest, run
`shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS`
on Linux. A checksum detects changed bytes. It cannot validate a proof
or authenticate the person who supplied the files.

Independent research by Attilio Castano, developed with AI assistance.
The archive preserves the repository's `LICENSE`, component license
texts and third-party notices in `Licenses/`. The experiment is
independent of Modular's official releases.
