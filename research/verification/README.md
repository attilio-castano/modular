# Exploring native formal verification in Mojo and MAX

**Can an inference compiler produce machine-checkable evidence of
correctness alongside optimized code?**

[Read the interactive article](showcase.html) to try a small proof,
follow a compiler decision and explore why an optimization may need an
extra condition. This guide covers the implementation and reproduction.

This experiment puts a proof checker written in Mojo beside two MAX
compiler decisions. A caller supplies the required observations
independently. A reader examines the programs. A separate producer can
suggest any proof. The checker reconstructs the propositions and accepts
only derivations of the required conclusions.

| Question | What the checker does |
| --- | --- |
| Did a [reduction](mathematics/tree_proof.mojo) see every input? | Prove maximality from local comparisons and coverage. Refute the unrestricted claim if a leaf is missing. Ties are allowed. |
| Did [fusion](max/fusion/README.md) preserve the requested index? | An opt-in MAX pass stages the rewrite on a copy. A typed MAP projection and a caller request enter the native gate before publication. |
| Where does [speculative decoding](max/decoding/README.md) resume? | A standalone reader uses two complete pre-JIT drivers and the next update module. Only a checked handoff can release the proposed bytes. |

**A concrete consequence for MAX.** The [block driver](../../max/python/max/pipelines/speculative/block_driver.py#L1749)
handles rows with no proposals inside a batch that has drafts. Can an
optimizer delete that check? For twelve deliberate edits we proved the
exact extra condition needed for all five stores. Such rows must have
prompt length one. A mixed batch can have a longer prefill chunk.
The current MAX code handles that case. The local experiment leaves
production behavior untouched.

[Measured results](RESULTS.md) · [Compiler correspondence](CORRESPONDENCE.md) ·
[Proof replay](PORTABLE.md) ·
[Mathematical appendix](APPENDIX.md)

## Read a proof in one screen

[first_proof.mojo](first_proof.mojo) uses the same logical kernel as the
compiler experiments. Run it from this directory with an installed Mojo.

```sh
mojo run -I core -I mathematics first_proof.mojo
```

The reader asks whether two arbitrary positions that agree after one
step were equal before it. The producer applies predecessor to both
sides of the assumed equality. The checker reduces advancing once to
successor, and taking the predecessor of a successor to the starting
position. It also rejects two deliberately inadequate proofs.

This is the step in [cancellation by induction](mathematics/increment_proof.mojo)
that lets the [handoff proof](max/decoding/handoff_proof.mojo) establish
uniqueness of the corrected position after **any** shared number of steps.

## Try the ten-minute tour

Start with [a proof in Mojo](showcase.html#proof). Keep the proposition
fixed and change the proof term. Then try [returning the score on both
sides of a fusion](showcase.html#fusion). Follow the [reduction](showcase.html#reduction)
through [two batches](showcase.html#handoff) and [a mixed prompt row](showcase.html#guard).
The page illustrates recorded outcomes. The Mojo programs check the proofs.

To run the proofs with an installed Mojo, use this directory.

```sh
python3 -B verify.py --out out/tour
cd out/tour/native-max
mojo run demo.mojo
```

The first command builds two isolated readers, runs the core and
application tests, then runs the tour. It keeps a source ZIP, its
expanded copy and a report. Omit `--out`
for a temporary run. The second invocation works entirely within the
new folder. See [the portable instructions](PORTABLE.md) for edits
to try. These examples exercise the native checker on recorded
projections. [Compiler correspondence](CORRESPONDENCE.md) traces what
the readers can recover from live programs.

## Run with local MAX

Run either command from this directory. Each output directory must be new.

```sh
python3 -B verify.py --cpu --out out/cpu
python3 -B verify.py --compiler --out out/compiler
```

The CPU experiment needs a compatible, already installed MAX Python
environment. It exercises the extracted scan loop, a missing-break
control, the checkout's graph builders on CPU and a carried request.
The compiler experiment adds the opt-in MAP pass, an independent finite
oracle, seven fresh pre-JIT captures, operand and caller edits and
independent replays.
It requires this checkout's cached kernel packages and evidence-enabled
`bazel-bin/GraphCompiler/tools/mo-opt/mo-opt`. Supply `--mo-opt` to point
at another compatible local binary. Neither command builds MAX or
downloads dependencies.

The compiler run produces one `native-max.zip`. It contains a MAP
transaction, full pre-JIT inputs, certificates and the 150 edited cases
as small byte patches. The saved [results](measurements.json) come
from that run. Replay needs no MAX build, models, GPU, Witness or Lean.
The basic tour uses Mojo alone. The optional edit replay uses Python's
standard library to reconstruct the inputs before native checking.
Both versions of the tour also check a counterexample to dropping the
inner commit select and the exact guard for all five stores. In the full
version this replays edit 12 against the embedded Mojo in the captured
module. The [standalone release test](tests/replay_edits.py) requires a
one-byte caller edit and all twelve conditional certificates to produce
zero candidate bytes.

For a new run, inspect `report.json` alongside the [recorded
measurements](measurements.json). The [evidence guide](PROVENANCE.md)
explains which fields identify the code and proof data. The separate
`--compare` command enforces the exact bytes of two historical ZIPs.
The [article has changed](RESULTS.md#interactive-article-edition) since
both editions, so a freshly packaged tour will have different bytes.

## What lives where

| Layer | Responsibility | How to challenge it |
| --- | --- | --- |
| [Logical kernel](core/kernel.mojo) | Check closed terms against ordered goals. The [codec](core/evidence.mojo) handles transport | Alter a type, root or frame |
| [Mathematics](mathematics/schedule.mojo) | Prove facts about naturals, sequences, scatter and reduction trees | Drop the coverage premise |
| [Program readers](CORRESPONDENCE.md) | Bind the caller's request to actual program edges | Swap the output field or width operand and reuse the proof |
| [Admission](max/admission.mojo) | Classify evidence and construct the negation of a selected claim | Submit a positive proof in refutation mode |
| [Release](max/decoding/review_block.mojo) | Require a full handoff before emitting the scan | Supply a valid proof of count alone |

The core has no knowledge of MAX or the two studies. The
mathematics uses the core and can run independently. For example,
[the reduction proof](mathematics/tree_proof.mojo) establishes validity
and maximality under coverage. Ties can go either way. The decoding
application separately proves why its winning index is unique.

Proof builders pass references to earlier facts, such as
[transitivity](mathematics/capacity_proof.mojo), at the point of use.
These names are conveniences for construction. The kernel still checks
every use. The initial arithmetic lemmas and some application facts
retain fixed positions in the ordered version-one format.

## What a verdict means

For required propositions `G`, the positive check asks for a derivation
of every member in order. To refute a selected observation `P`, the
adapter supplies that positive claim. The common code constructs
`P → (∀ Q : Prop, Q)` and asks the kernel to check a separate proof.
The refutation applies to that obligation and those inputs.

| Outcome | Evidence | Can release a replacement? |
| --- | --- | --- |
| `verified` | All requested conclusions check | Yes, subject to the adapter's checks |
| `refuted` | A proof of the selected negation checks | No |
| `invalid_evidence` | Malformed frame, ill-typed proof or wrong conclusions | No |
| `unsupported` | The input or selection falls outside the modeled domain | No |
| `inconclusive` | A limit, unavailable checker or disagreement prevents a decision | No |

[This opt-in fusion gate](max/fusion/review.mojo) also requires
a separate executable walk over the routes and coverage. The v3 ABI
retains its existing codes. Refusal stops the pass and discards the
candidate. A diagnostic can identify a wrong route without proving
its negation.

The [standalone consumer](max/decoding/review_block.mojo) writes
the exact candidate bytes on successful release. All other outcomes
withhold the program. The [store inspector](tests/inspect_store.mojo)
checks refutations and conditional proofs independently of release.
Neither study adds a proof checker to the token loop.

## Run the small checks

With Mojo on the path, run these commands from the repository root.
They use only the selected source folders and the standard library.

```sh
cd research/verification
mojo run -I core tests/test_core.mojo
mojo run -I core -I mathematics tests/test_mathematics.mojo
mojo run -I core -I max tests/test_admission.mojo
```

The [source manifest](distribution.py) stages the MAP reader, handoff
reader and store inspector separately from every proof producer. The
substantial checks run in compiled Mojo on the host. `comptime`
specializes the checker. The actual programs and proof terms are inputs
to that native code. Compilation, proof checking and inference are
separate costs.

## Limits

Trust remains in the calculus, kernel, Mojo toolchain, extraction,
statement builders, caller and publication mechanism. The mathematical
results concern the modeled observations. CPU executions, finite
enumeration and byte comparisons test other parts of the experiment.
They do not establish correctness of later compiler stages, generated
instructions, GPU execution or memory safety. See the
[fusion boundary](max/fusion/TRUST.md) and the
[decoding boundary](max/decoding/TRUST.md) for the precise
assumptions.
