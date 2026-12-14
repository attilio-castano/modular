# From a compiler edge to a proof obligation

A checked proof of the wrong proposition gives no protection. The first
question at each boundary is **which concrete fact justifies this input
to the statement builder?** The [evidence guide](PROVENANCE.md) identifies
which inputs you can inspect in this checkout.

The two cases are separate experiments. They do not form a verified
compilation chain from MAP to machine code. In both cases the caller
chooses the required observation independently of the producer. The
consumer constructs the statement from that request and the actual
program pair. A proof supplies no substitute program or request.

## Typed MAP fusion

The [C++ projection](../../GraphCompiler/tools/mo-opt/FusionProjection.cpp)
is the authoritative reader for the
[opt-in transaction](../../GraphCompiler/tools/mo-opt/CheckedReductionFusion.cpp).
It sees both modules while the candidate is a detached clone. The
[model](max/fusion/model.mojo) decodes v3 signed words. The
[obligations](max/fusion/obligations.mojo) interpret them.

| Fact | Authority | Check or assumption |
| --- | --- | --- |
| Caller order | Separately supplied source numbers | Exact arity and bounds. Never inferred from the outputs |
| Shape and operations | Typed declarations, row, cast and store regions | One graph, two builtins, 4 × 16 f32 or si32, axis 1, si32 index widened to si64. Reject outside the grammar |
| Source and coordinate | Row operand and the load's actual block argument, index and yield | Same source, correct iteration coordinate |
| Score or index | Result number of the stored reduction value before fusion and input of the widening call afterwards | Require field 1. A matching scalar type alone is ambiguous |
| Ownership and forwarding | Discardable attributes compared with actual SSA fields and slots | Attributes are evidence to check. They cannot override a different result |
| Output order | Enclosing operands, cast loads, stores and ordered output references | Resolve both routes against the caller. Repetitions are permitted |
| Coverage | Computed from all three reference streams | Every cast, original store and fused row participates. A separate finite walk must agree |
| Interpretation | Same abstract row observation on both sides | Trust builtin registration, tensor semantics, widening and the typed reader. No proof about NaNs or GPU scheduling |
| Publication | Compiler owns the clone and pass continuation | Only approval can move the candidate body into the original. Refusal stops this transaction |

The theorem quantifies over the observation function. Its routing result
does not assert numerical correctness of an arbitrary implementation of
ArgMax. The [independent tests](max/fusion/tests/live.py)
compare the observed words, request, terms and continuation separately.

The live calibration also moves all three casts behind the rows, tests
all six cast orders for each score type and renames their result values
and source locations. With sources [3, 0, 2], returns [0, 2, 1, 2, 0]
and request [3, 2, 0, 2, 3], one graph input goes unused. The expected
projection uses the inverse permutation for original output references.
The caller is fixed before compilation. Changing its last source must
stop the transaction and permit a denial on each side. A separate case
with two owners for the same output must stop without a route denial.
These are additional cases beyond the historical transaction counts.

## Pre-JIT decoding

The [native reader](max/decoding/native_block.mojo) consumes the
actual pair of full modules, optionally with the next-batch module.
An [independent Python reader](max/decoding/driver_oracle.py) checks
the same four original driver pairs. Its output cannot authorize release.

| Fact | Authority | Check or assumption |
| --- | --- | --- |
| Required behavior | Caller-owned request and chosen checking mode | One ordered mask for the complete driver. Checking a projection alone grants no right to emit bytes |
| Program identity | Complete module, loaded resource and byte length | Check framing, read the embedded Mojo and retain all uninterpreted bytes under a reviewed digest |
| Sampling algorithm | Reviewed chain and scan templates | The ABI, descending range, scan start, default and origin are fixed by the recognized templates. The loaded integer reduction supplies the sentinel and the actual field stored from ArgMax |
| Driver decisions | Or, Select, Add, Cast and store operands from the loaded function | Check types and definitions. Interpret both sides independently via [five stores](max/decoding/effects.mojo) |
| Direct gather | Separate functions, accepted-count and prefill stores, reload layout | Check intermediate stores. Reviewed dispatch and load bindings identify the reloaded registers |
| Postcondition | Actual stores compared with caller semantics | Prefill, accepted count, committed length, gather and logical position, including the greedy target prefix under the stated budget |
| Width correction | Next module's shape-read argument and its path into the signed delta | Slots 13, 12 and 10 mean previous verified, previous generated and current width under the reviewed ABI. Compare the selected value with the previous verification width |
| Carried row | [Handoff](max/decoding/handoff.mojo) and scatter laws | Assume the optimistic host update, in-range arithmetic, a unique intended source per destination and the same next module at use |
| Publication | [Native consumer](max/decoding/review_block.mojo) | Emit the exact checked candidate on success and no bytes on failure |

A digest identifies the fixed remainder under the collision assumption.
It does not prove the interpretation of those bytes. An unknown program
must be withheld, even if a human believes it equivalent. A changed
operand in a supported program can yield a different, refutable claim.

## What evidence can establish

- The kernel checks all requested closed conclusions. For a denial it
  checks a separate derivation of a selected claim's negation.
- Executable checks include parsing, type and domain guards, coverage,
  byte comparisons and publication control. These belong to the trusted
  mechanism or its tests.
- CPU experiments and finite comparisons test the interpretation on
  concrete cases. They cannot establish universal properties of the
  compiler, floating point, device execution or physical KV storage.
- A trusted caller still has to supply the right specification and use
  the checked program under the same assumptions. The native checker
  itself relies on its implementation and the Mojo toolchain.

### Checking representation changes

The [execution reader](max/decoding/execution.mojo) numbers
flat locals by definition order, then resolves all uses, including
forward references. It preserves argument names and result selectors.
The [edge checks](max/decoding/bindings.mojo) follow the
returned tensor buffers and the dimension feeding the correction. A
second line of defense pins the normalized module. Reordering unrelated
operations or changing the printed grammar still requires review.

[Calibration](tests/test_correspondence.py) asks the actual optimizer
to parse and print all eight originals and their renamed counterparts.
It compares the resulting bytes, checks both width denials and the
position denial after renaming, and requires exact output bytes on all
four accepted comparisons. A control that changes an edge must never
release a candidate. The optimizer is absent from the native reader.

The native reader distinguishes the signed weighted reduction from a
second ArgMax in the same resource that handles floating-point logits.
The integer score and index both have type si64. The checker reads the
store operand and the Boolean padding expression, constructs the actual
score, and checks which value the chain returns. Only these two sites
are normalized for the residual digest. A logits field edit is outside
the fragment. [Independent controls](max/decoding/weighted_controls.py)
read the fields using a different parser, check the changed conclusions
and replay each denial against the corrected program as a negative test.

## Which claim is needed?

The native block reader reconstructs all three inputs for a handoff.
A caller interested in a narrower property can inspect the same two
drivers independently. For example, a bad position store can leave the
raw count and the greedy token choice intact. It must still prevent
publication. The marker result concerns the specification itself.

| Request | What the checker must establish | Roots | Nodes for two conditional gathers |
| --- | --- | ---: | ---: |
| count | A covered reduction exists. A valid maximum exists. The returned field of every permitted winner, including every covered tree, and the forward loop give the requested count | 6 | 13,144 |
| tokens | Count plus the budget, stopping condition and target prefix at both sites | 12 | 18,268 |
| driver | Tokens plus five stored values and five decode consequences on each side, including position | 32 | 20,377 |
| handoff | Driver plus the necessary and sufficient width, the unique balance for each stored position, and its indexed update under the scatter premises | 42 | 23,434 |
| marker | A constant marker can hide a real draft at every positive width. A token-only test cannot determine provenance | 13 | 1,962 |

The caller chooses the claim. The [native consumer](max/decoding/review_block.mojo)
uses the name only to select independently constructed
[goals](max/decoding/contracts.mojo). Only the fixed handoff
scope can emit bytes through `--release`. It requires the
same next module at use. A separate check of `marker` takes no program.

The [proof builder](max/decoding/construct.mojo) names the
conclusions it needs when it constructs them. A producer-only
[backwards walk](max/decoding/slicing.mojo) retains every
dependency, including variable types, both case arms and uses of earlier
closed facts. The kernel checks every submitted node. The [scope test](max/decoding/tests/test_scope.mojo)
compares the 20 pairs of proof terms and propositions to a reference
digest embedded in the test. The serialization preserves node order
and sharing. The [CLI tests](tests/test_contracts.py)
substitute proofs across scopes, alter requests and frames, and compare
all emitted bytes with the captured candidate.

### Calibrating the store semantics

[The scalar interpreter](tests/test_stores.py) follows local definitions
in generated Mojo. It assumes the reviewed order and roles of tensor
loads. It tries each alternative earlier register of the same modeled
type at each variable operand or final store, and both integer literals.
The equality inputs and intermediate split stores are fixed. It runs
the split functions in dependency order and reloads the accepted count.

For each complete module the independent reader projects the edited
bytes. A [point check](tests/test_stores.mojo) asks the kernel to
reduce each of the five store expressions to its observed numeral.
The 154 programs include four originals and 150 one-operand edits.
Twenty-four rows per program give 18,480 store comparisons.
An intentionally wrong expected value must fail.

The four original handoff proofs released the matching captures.
138 changes affected a sampled observation. Twelve more left every
sample unchanged but also lost approval with the old evidence.
A finite test cannot settle those twelve cases. The logical claim
about each changed program still needs its own derivation.

### Fresh evidence for a changed program

One edit replaces `accepted + 1` with `raw + 1` before the commit
selects. This changes a live intermediate value when the row is absent.
In that branch the later selects use the prompt length. In a real decode
the two counts agree. Prefill also takes the prompt length.

The [adapted producer](max/decoding/effect_proof.mojo) accepts
the projected operands as an **untrusted hint**. It splits on steps
and absence. For each leaf it proposes reflexivity of the required
store while leaving the raw count, prompt length and prior position
symbolic. The independent checker infers whether the actual expression
reduces to the same term. The producer then carries the specific
position theorem through to the next batch.

The unchanged reader and kernel accepted the four originals and twelve
edits with fresh proofs. The twelve edits change the input to the
increment, a guard on a commit select, the gather guard or the value
passed to the gather store. Each still satisfies the **entire** handoff
contract. The proof covers arbitrary modeled inputs beyond the sampled
rows. The edits are deliberate changes to captures. There is no claim
that the optimizer currently proposes them.

To replay a single proof, supply a complete module pair to
`review_block --project`, save the output as `hint.graph`, then run
`certify --adapt handoff hint.graph one.request`. Give the resulting
terms to `review_block --release CHAIN SCAN NEXT one.request PROOF`.
Only the producer sees the hint file. The consumer rereads all three
programs and obtains the request independently.

### From a failed example to a checked negation

For the remaining 138 edits the scalar interpreter supplies a possible
distinguishing input. A [separate Mojo producer](tests/store_proofs.mojo)
applies a hypothetical universal store equality to that row. Suppose
the two values would be `u` and `v`. Applying predecessor
`min(u,v)` times separates zero from a successor. A proposition true
on the first numeral and false on the second would be preserved by
equality. Transporting its proof gives a contradiction. If the input,
the direction or the proposed separation is wrong, this argument need
not type-check.

The [independent inspector](tests/inspect_store.mojo) receives only the
three complete programs, caller request, selected side and field, and
proof. It reconstructs the 42 handoff propositions and selects the
actual store equality after the 12 token judgments. The common admission
code constructs the negation and the kernel checks the derivation. The
inspector has no emission path. A failed positive proof alone would not
establish any of these negations.

| Selected equality | Refutations |
| --- | ---: |
| Accepted count | 22 |
| Committed length | 54 |
| Gather index | 10 |
| Position | 52 |

Each edit has one selected refutation. More than one store can change.
The tests also replay each denial against the corresponding original
module pair and require rejection. They also change the selected side
or ask for a denial of the unchanged prefill field on the edited pair.
Those proofs must fail even though the programs are identical to the
ones that supplied the successful denial.

### Why a batch with drafts still needs the no-proposal check

Consider entry 12 in the saved edit index. This changes the first value
operand of the inner commit select to its second value. Let `s` be the
logical step count for the batch, `d` the row's absence flag, `q` its
prompt length and `a` its clamped accepted count.

```text
original    if s = 0 then q else if d then q else a + 1
shortcut    if s = 0 then q else a + 1
```

For twelve of the 138 refuted edits the following is an exact condition
for equality of **all five** stored values on the edited side.

> If the batch has positive steps and this row has no proposals,
> its prompt length must be one.

The [16 judgments](tests/inspect_store.mojo) cover five stores in each
of three cases. For `s = 0` or for `s > 0` and `d = 0`, equality needs
no restriction on `q`. For `s > 0` and `d > 0`, equality follows from
`q = 1`. The last judgment proves necessity in that branch. Equality of
just the committed lengths forces `q = 1`. The derivations leave the
raw count, prior position and other row parameters symbolic. Replacing
the edit with the original invalidates the necessity claim, which the
test checks in all twelve cases. The other 126 refutations use witnesses
that already satisfy the proposed condition.

This has a direct consequence for [MAX's nested select](../../max/python/max/pipelines/speculative/block_driver.py#L1749).
A batch with real drafts can include a prefill row with a multi-token
chunk. A one-token test cannot justify deleting the inner check.
The unrestricted release gate continues to withhold all twelve cases.
No proof here establishes that a scheduler enforces a narrower domain.

The [CPU experiment](max/decoding/test_driver_cpu.py) executes the
checkout's greedy acceptance and block cache update with synthetic
inputs. It evaluates both alternative commit expressions in the graph.
For `s = 3, d = 1, k = 0, q = 3, p = 5`, the original and the early
increment reach 8. The shortcut reaches 6. Twelve of 20 mixed rows and
zero of 20 prefill-only rows differ. This calibrates the mathematical
model at the acceptance boundary. It does not run the edited GPU
modules or establish which rows a production scheduler will submit.

The full [portable replay](PORTABLE.md) ships four base modules and
150 indexed byte edits with complete module digests. The
[standard-library harness](tests/replay_edits.py) reconstructs the
inputs and calls independent Mojo readers. Each of the 12 positive
proofs must release the exact candidate. All 138 denials and the 12
additional guard proofs must check again.
