# Exploring native formal verification in Mojo and MAX

Read the [interactive research article](showcase.html) offline. Start
with a one-step proof, then follow the checker into a MAX compiler pass
and two batches of speculative decoding.

Unpack the ZIP. From inside `native-max/`, with Mojo on your path, run

```sh
mojo run demo.mojo
```

Look for a verified position of **580** and two refuted width choices
giving **579** and **583**. The last example both refutes a shortcut and
checks the exact condition under which it works. All four sections should
finish with exit status zero. The refutations are successful proof checks.

The first run compiles the tour. Native CPU code then constructs or
replays evidence outside the inference loop. The tour needs only an
installed Mojo toolchain. It requires no network, model, MAX build, GPU
or external prover. The reference run used Mojo 1.1.0 on macOS arm64.
The one-step proof and full tour also ran on Mojo 1.0.0 and
1.3.0.dev2026102605 on the same Mac. Linux replay remains untested.

* In [the first example](showcase.html#proof), change the proof term.
  The goal stays fixed. JavaScript illustrates the cases and displays
  recorded results.

* Read [the mathematical appendix](APPENDIX.md) for the propositions,
  their connection to the programs and the assumptions they need.
* The `mode` file says where replay starts. Both variants check the
  same four examples. `projections` uses recorded driver graphs and
  explicit width choices. `modules` also reads complete pre-JIT files.

## A proof you can read in full

Run `mojo run first_proof.mojo` and open [the source](first_proof.mojo).
It proves `a + 1 = b + 1 → a = b` for arbitrary natural numbers.

* `g` describes what the reader wants. `g.n()` names an arbitrary
  natural number. `pis` binds both numbers and the equality hypothesis.
* `p` proposes a proof. Given `h` equating two successors, `congruent`
  applies predecessor to both sides. `lams` binds the three inputs.
* The kernel in `kernel.mojo` checks the proof against the requested goal.
  Advancing by one reduces to successor. Taking its predecessor recovers
  the starting position. This same reasoning appears in the induction
  in `increment_proof.mojo`.

Expect three outcomes. `VERIFIED` means the conclusion checks.
`MISMATCH` means returning the hypothesis proves a different statement.
`INVALID` means the proposed root still needs unbound inputs. The last
two are deliberate controls. Neither refutes the theorem.

## Four experiments to try after the first proof

1. A row of sixteen scores has its maximum of 10 at column 2.
   [Route the score](showcase.html#fusion) on both sides. Both agree and
   both violate the request for an index.
2. A comparison tree can return the wrong winner if it never sees a
   column. [Skip a column](showcase.html#reduction) to change the
   accepted count from one to five.
3. A decoder verified seven proposals and accepted one. Starting at
   578 it should commit two tokens and resume at 580. In the
   [handoff](showcase.html#handoff), select **Generated**. Try making
   the three widths equal. The wrong choice now appears to work.
4. A shortcut that commits one token for a row without proposals
   works for a single-token prompt. Change the prompt length to three
   and inspect [the guard](showcase.html#guard) that makes the shortcut sound.

## Check a different question against the same proof

Try the MAP evidence in a separate process. The first command checks
the positive contract. The second checks the negation of one route.

```sh
mojo run replay.mojo examples/si32.graph examples/aba.request examples/si32.proof
mojo run replay.mojo --refute candidate 0 examples/both-score.graph examples/aba.request examples/both-score.refutation
```

In the second command change output 0 to output 1. That denial must fail.
The small tour reads the recorded projection in `examples/`. The full
tour reads `transaction/` and compares the caller with the independent
request. Its before and after files document the actual pass run.
Replay starts at the typed projection and does not repeat extraction.

## Complete modules

The remaining commands require `mode` to say `modules`. Build the
standalone reader and ask which operand feeds the shape read.

```sh
mojo build review_block.mojo -o review_block
./review_block --width programs/previous.mlir
./review_block --width programs/generated.mlir
./review_block --check handoff programs/chain.mlir programs/scan.mlir programs/previous.mlir examples/one.request programs/handoff.proof
./review_block --refute-width programs/generated.mlir programs/generated.refutation
```

Expect `%arg13`, `%arg12`, `VERIFIED handoff 42 23434` and a `REFUTED`
receipt. Now **reuse the original proof**. In the handoff command above
replace `previous.mlir` with `generated.mlir`. Expect a nonzero exit and
`invalid_evidence`. That failure alone says nothing about whether another
proof would work. The separate refutation establishes the stronger result.

To see why this distinction matters, go back to `previous.mlir` and
replace `scan.mlir` with `raw.mlir`. The old proof fails again. Now
replace `handoff.proof` with `raw.proof`. This time the fresh proof
works. The changed sum uses the raw count. Later selects discard it in
the prefill and absent cases.

## Replay 150 edits

To check the actual release behavior, run from the bundle root with
Python 3.10 or newer and the same Mojo toolchain.

```sh
mojo build review_block.mojo -o review_block
mojo build inspect_store.mojo -o inspect_store
python3 -BS replay_edits.py ./review_block ./inspect_store
```

This optional harness uses the Python standard library. First it asks
the reader to release the original candidate, then changes one byte of
the next batch in a temporary copy. The stale evidence must fail with
empty standard output, and a separate refutation must check.

Then it reconstructs each complete module from one of four bases and
small byte changes in
`programs/edits/index.json`. It checks the digest before asking the two
Mojo readers to check the evidence. File numbers use zero-based index
positions. The handoff reader alone can release a candidate.

* 12 edits have fresh handoff proofs. Successful release must return
  exactly the submitted scan bytes.
* 138 have proofs refuting one required equality. Fields 0 through 4
  are prefill, accepted count, commit length, gather index and position.
* Among those 138, twelve also have a conditional proof. Try reading
  entry 12. A proposed shortcut commits one token for an absent row in
  a batch with drafts. A three-token chunk requires three. Positions
  starting at five become six and eight respectively. All five stores
  agree exactly when a positive-step row with no proposals has prompt
  length one, with no extra restriction in the other two cases.

The script also submits each of the twelve valid conditional proofs to
the release reader. All must fail with zero bytes emitted. A scheduler
would still need to establish the condition at every use.

## Trust and scope

The checker knows functions, equality and natural-number induction.
The adapters supply the statements. The reader recognizes a small
family of complete modules and pins uninterpreted parts with a digest.
A hash checks identity. It cannot establish an interpretation. Trust
the stated ABI, shared target choices, successful operations, representable
arithmetic, unique carried-row mapping, the host update, the checker
implementation and toolchain. The caller must use the same checked
candidate and next batch. The width edits and the changed store are
deliberate controls. This experiment neither runs GPU kernels nor proves
correct code generation or physical KV memory safety.

`SHA256SUMS` covers the distributed files other than itself. Run
`shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on
Linux to check the unpacked contents against that manifest. This detects
changes relative to the supplied list. It does not authenticate the ZIP.
The bundle contains source and data only. The checkers
`replay.mojo` and `review_block.mojo` compile separately from the producer.
