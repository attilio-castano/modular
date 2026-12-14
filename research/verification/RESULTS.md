# What the compiler experiment established

The most useful result is an exact condition for a tempting MAX
simplification. A caller may want to remove the inner selection in
[the block driver's commit rule](../../max/python/max/pipelines/speculative/block_driver.py#L1749).
Even a batch that is decoding can contain a row still committing a
multi-token prompt. A proof for single-token rows alone would miss it.

## A decision a compiler could use

A positive-step batch has a row with no proposals. Its clamped accepted
count is zero. MAX commits the prompt length `q`. The shortcut commits
`0 + 1`. On a row starting at five, with three prompt tokens, those
give **eight and six**. The checkout has the protective selection.
The shortcut is an experimental edit.

For twelve edits, Mojo checked all five stores under the condition
`(steps > 0 and absent) implies q = 1`. In that branch even equality
of the two commit lengths implies `q = 1`. This is an exact boundary
for these equations. It suggests what a compiler would have to establish
upstream to justify the shortcut. The general reader keeps rejecting it.

We edited one operand at a time in four MAX pre-JIT drivers. The
[method](CORRESPONDENCE.md) enumerates the alternative earlier registers
of the modeled type and changes literals in a selected decision fragment.
It fixes the equality inputs and intermediate split stores. Half of
the 150 distinct changes affect the weighted driver, half the scan.

| Outcome on the edited program | Edits | Evidence |
| --- | ---: | --- |
| Full handoff verified | 12 | The original proof stopped working. A new derivation covers the changed intermediate, and release returns the exact requested scan bytes |
| Unrestricted store refuted, exact guard proved | 12 | A counterexample to a required equality and 16 judgments establishing the condition above |
| Store refuted on a row meeting the guard | 126 | The test checks the guard on the concrete witness. The proof refutes a required store equality |

Reusing the corresponding original proof failed on all 150 edits. Rejection alone
could not have made this distinction. Every refutation was checked
against one of the actual 42 handoff obligations. All 138 denials
and the 12 conditional proofs failed when substituted onto the original
programs. A further 288 substitutions selected the other program or
an unchanged prefill field. All were refused. The inspector has no
authority to release code.

The [CPU comparison](max/decoding/test_driver_cpu.py) used the checkout's greedy decision and cache update
on synthetic inputs. Moving the increment before clamping agreed on
all 40 rows. Omitting the inner select changed 12 of 20 mixed rows and
zero of 20 prefill-only rows. These are executable observations of MAX
expressions, separate from the derivations about the edited programs.

## Other evidence

| Boundary | Check | Limit |
| --- | --- | --- |
| Reduction | A proof of maximality for covering comparison trees and a checked counterexample without coverage | Leaves tie choice open. The weighted integer application proves uniqueness separately |
| MAP fusion | 50 live transactions on the local opt-in pass. 24 published and 26 rolled back. Four startup controls and 34 individual route denials | More than one route can be refuted per transaction. A refusal need not have a route refutation |
| MAP oracle | Of 32,768 requests, 1,088 had the right observable values and 192 also covered every site. The active gate agreed on every case | Exhaustive for this finite family only |
| MAP emission | Four checked runs matched ordinary fusion through printed pre-JIT IR and Mojo source. Two controls were blocked | Three integer cases had different graphs and identical kernel source. The caller still matters |
| Pre-JIT inputs | Seven fresh captures. Eight SSA renamings agreed after optimizer printing. Four exact emissions, three denials after renaming and 15 unsupported rewires | A fixed ABI and reviewed residual templates remain trusted |
| Scope | Five independently requested claims, four valid gather pairs and 60 blocked requests or evidence substitutions | Only the complete handoff authorizes release. Marker provenance is a separate theorem |
| Store calibration | 154 programs × 24 rows × 5 stores = 18,480 scalar comparisons, plus a deliberately incorrect expected value | Finite calibration of the reader and interpretation |
| CPU observations | 131,137 scan rows, 65,536 extreme-value masks per reduction, 1,548 driver rows, 20,736 response trials and 2,080 overlap transitions | The missing break and changed tie rule were detected. No GPU execution or physical KV validation |

The MAP pass owns a private candidate and controls pass continuation.
The decoding reader runs alongside the compiler. It can return exact
candidate bytes, but it cannot force a future caller to run those bytes
or to reuse the checked next-batch module. The two studies establish
different parts of the original research question.

Approval still leaves the optimizer with a cost decision. A proof of
agreement permits a substitution under its premises. Choosing between
a scan and a reduction on a particular device requires separate evidence
about memory and throughput for the relevant shapes.

## Cost on this host

The [recorded compiler-backed run](measurements.json) used an arm64
host, Mojo 1.1.0 (8189361e), installed MAX 26.6.0 and the already-built
optimizer identified in the report. One warm-up was discarded. Times
below are medians of nine measurements, in milliseconds.

| Requested claim | Roots | Nodes | Bytes | Construct | Kernel check | Total check in memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 6 | 13,144 | 181,338 | 0.245 | 6.668 | 52.677 |
| Tokens | 12 | 18,268 | 257,808 | 0.353 | 10.779 | 73.905 |
| Driver | 32 | 20,377 | 290,287 | 0.422 | 30.976 | 145.779 |
| Handoff | 42 | 23,434 | 336,731 | 0.488 | 18.869 | 158.232 |
| Marker | 13 | 1,962 | 25,860 | 0.146 | 1.388 | 1.444 |

For handoff, the [native harness](tests/cost.mojo) spent most of the
time reading the program structure. It measured 125.180 ms for that
step, 0.048 ms to build the required statements, 0.577 ms to unpack
the certificate and 18.869 ms for the kernel. The total measures that
interval directly. Separate medians need not sum to its median.
Construction (0.488 ms) and serialization (0.936 ms) fall outside that
interval. The timed handoff proof must equal the distributed one.

The [whole-process measurements](tests/measure_claims.py) include startup
and file I/O. A handoff check took 95.61 ms and a release returning the
candidate took 101.81 ms. Each release was compared with the complete
candidate. The earlier 135-root handoff had 32,228 nodes and 470,203
bytes. The focused certificate uses 27.3% fewer nodes and 28.4% fewer
bytes. It leaves intermediate lemmas inside the proof and separates
the independent marker claim.

These timings came from separate samples on a shared host. In this
run the median in-memory check exceeded the whole-process median.
The difference cannot estimate startup or I/O overhead. Use the
measurements to identify work inside each sample. A controlled
comparison would be needed to attribute changes across revisions.

Building the isolated handoff client took 11.78 s. Building its producer
took 15.18 s. Each of seven MAX captures took 2.75–3.49 s in a single
run. The proof work runs in native host code before publication. None
of these numbers measures inference latency, tokens per second or a
production speedup.

## Source and reproducibility

[The manifest](distribution.py) names the files in each isolated build.
The unchanged logical core is 95 lines of syntax and 316 lines of kernel.
The MAP reader has 965 lines, the handoff reader 2,753 and the store
inspector 2,692. These counts include shared code and cannot be added.
The full portable distribution has 54 Mojo files and 6,319 physical
lines, including the tour and producers.

Two compiler runs produced identical 3,015,739-byte ZIPs. The repeat
used a clean export of the tracked sources, a fresh cache and the same
local optimizer and 32 compiled packages. Its stable observations and
tool identities matched. The 190 data files (39,901,241 uncompressed
bytes) include the patch index. The [evidence guide](PROVENANCE.md)
explains how those inputs were fingerprinted. The separately prepared
replay copy had the same ZIP digest. From an unpacked path containing
spaces and a clean home directory, every command in the
[guide](PORTABLE.md) worked as described. All 252 manifest entries
matched before and after replay. The one-byte edit and each of the
twelve conditional proofs produced no candidate bytes at release.

The projection tour ran with Python site packages disabled. The
[one-step proof](first_proof.mojo) and full [native tour](demo.mojo)
printed matching results on Mojo 1.0.0 (ed45d567), 1.1.0 (8189361e)
and 1.3.0.dev2026102605 (45333b2b) on the same Apple Silicon Mac.
Only 1.1.0 was used for the compiler experiment. Linux remains untested.

### Interactive article edition

The measured run and one later documentation update have separate
[archive fingerprints](verify.py#L170). The latter ZIP was 3,022,934
bytes. Only `showcase.html`, `README.md` and `SHA256SUMS` differed. All 54
Mojo sources and 190 data files were byte-identical. The compiler and
native proofs were not rerun for that editorial update.

The [article](showcase.html) was revised again after both archives.
The [recorded results](measurements.json) still refer to the original
run. To generate new evidence, follow the [compiler instructions](README.md#run-with-local-max).
The [archive comparison](verify.py#L182) accepts only the two historical
editions, so new packaging will fail the final ZIP check even if all
earlier comparisons succeed. Running the [Mojo readers](PORTABLE.md)
checks the proofs independently of that comparison.

Trust remains in the calculus and checker, Mojo
implementation, projection and statement builders, caller intent,
successful primitive semantics, arithmetic ranges and publication path.
There is no proof of the compiler backend, hardware, memory safety or the
scheduler.
