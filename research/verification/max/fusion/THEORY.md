# What the caller observes

Consider a deterministic two-field reduction. Number the score field 0
and the index field 1. A **route** selects a source tensor, a row and a
field. For an interpretation V, the value returned along a route is

```
V(source, row, field).
```

V includes the common widening operation. Natural numbers model observable
values here. They can encode a finite bit pattern. The proofs never compare
two floating-point scores. We assume the fold and widening have the same
meaning on both sides and that a store followed by the corresponding
load at that row is exact.

## Four ideas the kernel checks

The independent [statements](laws.mojo) and [proof terms](lemmas.mojo)
have no dependence on MAX or its compiler. Together they yield eight
general results and 136 closed results about a finite example. Compiler
initialization checks the eight general results alone. The other 136
belong to the demo and tests.
The checker uses dependent functions, equality, transport and recursion
from the existing [Mojo kernel](../../core/kernel.mojo).

### 1. A test for observation

For x and y triples of natural numbers, define

```
Obs(x, y) := ∀ V : Nat → Nat → Nat → Nat,  V(x) = V(y).
```

Specialize V to each of the three projections to recover coordinate
equalities. In the other direction, transport reflexivity through the
three coordinates. Two routes agree for every interpretation exactly
when their coordinates agree. This stronger statement avoids relying on
a particular dataset where different rows happen to have the same winner.

For output j the required route at row r is (request[j], r, 1).
Both graphs must agree with it. If both select the score instead, their
mutual agreement does nothing to establish the request.

### 2. Who chooses the evidence?

For one output let b be its original cast number and a its fused row
number. Let p map casts to the stores they actually load. In the previous
checker a derivation supplied four entries. For **any** residual
predicate R, the following are equivalent.

```
∃ c k f h, c=b ∧ k=p(c) ∧ f=a ∧ h=1 ∧ R(c,k,f,h)
R(b,p(b),a,1)
```

Eliminate the existential by substituting h, f, k, then c. The final
substitution rewrites c under p as well. Conversely the four canonical
entries with reflexivity proofs witness existence. The proof uses
impredicative encodings of conjunction and existence. The residual
predicate is arbitrary, so the result also applies when its other
arguments describe a larger graph. The [typed reader](TRUST.md) explains
how this experiment obtains the routes from the compiler.

### 3. Observation and completeness have different jobs

Represent domains by predicates. Write Covers(D, f, T) when every
predicate true on the image of D under f holds throughout T. For finite
lists this is ordinary inclusion of the target in the image. Pick the
predicate “occurs in the list” for one direction. Apply the hypothesis at
a witnessing position for the other.

Let O denote output positions and K site numbers. The kernel checks

```
Covers(O,b,K) ∧ Covers(K,p,K)  ⇒  Covers(O,p∘b,K)
b(O) ⊆ K ∧ Covers(O,p∘b,K)    ⇒  Covers(K,p,K).
```

For the first implication, pull a predicate back along p and apply
coverage twice. For the second, the range bound on b lets us specialize
any predicate on p(K) to p(b(O)). Thus once the casts are covered and
in bounds, store coverage can be checked on p alone. Fused site
coverage is still independent. In the equal-count fragment p is then
a permutation by finite cardinality. No permutation axiom or decision
procedure is used.

Missing a site can violate this structural policy even if the tuple is
correct. Dead-code elimination and common subexpression elimination would
need their own policies.

### 4. One separating input for the integer example

For source s in {0,1} and row r in {0,1,2,3}, let t = 4s+r. In a row
of sixteen zeros put 8+t at column t. The unique maximum is 8+t and
its index is t. Both results fit the same signed integer type. Both look
like plausible indices. Define

```
D(s,r,f) = 4s + r + 8(1−f).
```

The kernel evaluates all sixteen applications and proves each of the
120 unordered pairs distinct. For i < j, take i predecessor steps, then
distinguish zero from a successor by transporting a true proposition to
false along the supposed equality. The expected goals expand D from
its coordinates. The proof producer uses only the ordered numerals.

Consequently this input separates all **fixed** choices of source, row
and field in this example. The implication back to a concrete computation
requires that it really selects a fixed route and that the reduction
returns the stated values. It says nothing about an arbitrary program
that branches on this input, or about a backend changing numerical
semantics.

## Can one input be a complete test?

Here is a separate, machine-checked answer for that restricted question.
The [statement](calibration.mojo) takes eight literal rows. It constructs a
scalar ArgMax from first principles in the kernel language. Start with
the first cell and its index. Replace the pair only on strict improvement.
To compute a > b, apply the predecessor function b times to a, then test
for a successor. This works on these nonnegative scores. The dual
experiment uses ArgMin on the elementwise complement 23 − value.

Write M(s,r,f,t) for membership in the sixteen computed tuples of source,
row, field and returned value. Membership means that any predicate of four
arguments true on the entire list holds on this tuple. The kernel checks
one closed theorem for each operator.

```
∀ V s r f t s' r' f' t',
  M(s,r,f,t) → M(s',r',f',t') → t = t' →
  V(s,r,f) = V(s',r',f').
```

The [proof](decode_proof.mojo) knows neither the rows nor the algorithm.
Given V, it builds a table W of sixteen values. For ArgMax set W(t) to
V at the index route numbered t and W(8+t) to V at its score route.
For ArgMin the score goes at 15−t. Here 0 ≤ t < 8. Eliminate the first
membership with the predicate V(s,r,f) = W(t) and the second with the
reverse equality. All thirty-two cases are reflexivity if the table is
correct. Transport along the observed equality, then along the second
decoder equality. The kernel must reduce the **actual fold expressions**
in the statement to accept those proofs.

This proves that agreement on one input entails agreement under every
interpretation of these fixed routes. The converse follows by choosing
the interpretation on this input. Applying the result pointwise lifts it
to output tuples. Neither result establishes metadata, coverage or that
the IR-to-route projection is faithful. The live pass uses the direct
equations below. It does not run calibration inputs, or admit ArgMin IR.
The [calibration tests](tests/test_calibration.mojo) alter a score, move
a winning tie earlier and later, and exchange the two decoders.

## How a concrete transformation is checked

The v3 [decoder](model.mojo) receives signed words for the input count,
score tag, K site records and S pairs of output references. It never
receives a proof or request within that vector. A separate request has
S source numbers. Well-formedness checks all lengths and signed bounds
before any graph index or unary numeral is used.

Let L be the actual cast loads, X and D the original loaded sources and
stored fields, Y and E the fused loaded sources and selected fields.
The [independent goals](obligations.mojo) contain the following two
propositions for each output j. Here b and a denote the original and
fused output references, and s is the caller's request.

```
∀ r V, V(X(L(b[j])), r, D(L(b[j]))) = V(s[j], r, 1)
∀ r V, V(Y(a[j]),    r, E(a[j]))    = V(s[j], r, 1)
```

The extractor checks the row coordinate in the IR. Each lookup is a
binary decision tree of natural number cases. The goal builder quotes
the ordinal low bit first. After d steps the remaining entries have
indices agreeing with its low d bits, in order. The final unpaired
entry at a level can be retained because the requested index is in
bounds. Apply the same lookup to the identity table to recover each
ordinal for the site or coverage equations. The proof producer uses
ordinary numerals, independently of this construction.
The [producer](prove.mojo) simply proposes reflexivity at V(s[j],r,1)
for each side. It cannot decide which graph edges the checker follows.

For each of the streams b, L and a, require a proof with this type,
where R is any proposition.

```
∀ P : Nat → Prop, ∀ R : Prop,
  (P(0) → … → P(K−1) → R) →
  P(edge[0]) → … → P(edge[last]) → R.
```

This is a conjunction of K membership claims with a shared list of
premises. To recover membership of i, take R = P(i) and the function
that returns its ith argument. Conversely the producer can apply any
given function to a witness for each site. On a missing site it uses
the first premise as a fallback. The resulting proof is well typed
but establishes a different claim. By the two composition laws above,
requiring coverage of L and b is equivalent here to requiring coverage
of L∘b and b.

There are also eight equalities per site. They bind the original and
fused operands to their loads, the cast producer to its load, the two
owner entries to (0,1), the forwarded field to the actual field, and the
two slot entries to (0,1). Four reflexive header judgments bind the proof
to the counts and score tag. The full list has 7 + 8K + 2S judgments.

The [reviewer](review.mojo) additionally walks the edges and marks used
sites to diagnose a concrete violation. It requires independent agreement
for both success and a semantic refusal. A corrupt proof of a correct
claim is inconclusive. A resource limit is a separate outcome.

## Proving an output wrong

On a route refusal the capture library can also produce a
[counterexample term](counterexample.mojo). The verifier reconstructs
the ordinary required propositions from scratch. Given a side and output
position it selects exactly that observation O and asks for

```
O → (∀ R : Prop, R).
```

Assume O. For the two-input case, specialize it at row 2 and the
distinguishing interpretation D. In the [integer example](examples)
this yields 10 = 2. Apply the predecessor twice, then use the equality
to transport a proof of 0 = 0 to falsehood. For a different input count
one of the source or field projections suffices.

The negative checker asks for the negation of one obligation. It makes
no assertion about other outputs, or even which input program supplied
the term. Identical obligations can reuse a term. A rejected approval
alone, including one with stale metadata, cannot establish a refutation.
The live experiment requests negative evidence at the first wrong
output on each affected side. The pass reports structural coverage
failures with a separate finite diagnostic.

## Proving that coverage is independent

The [independence test](tests/test_direct.mojo) uses two sites that both
read A. The caller requests A, A, A. The original casts are 0, 1, 0
while the fused references are 0, 0, 0. The usual positive proof fails.
Retain all 28 other judgments and negate exactly the final coverage
obligation. The kernel accepts this new list of 29 propositions.

To refute coverage choose P(i) true precisely at zero, and R falsehood.
Each of the three edges supplies P(0). A function requiring both P(0)
and P(1) can return its second argument as a proof of falsehood. Thus
the supposed coverage theorem entails falsehood. Changing only the middle
edge to 1 leaves the observed tuple unchanged, invalidates the refutation
and admits all 29 positive judgments. This is a projected example. An
actual fuser can instead remove an unused result and leave our grammar.
