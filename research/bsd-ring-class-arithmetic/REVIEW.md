# Review of the split-submodule and ring-class assembly

Date: 2026-11-28.

**Result:** no mathematical defect or hidden arithmetic hypothesis was found
in the reviewed versions of `SplitSubmodules.lean` and `RingClass71.lean`.
The actual relative Picard kernel is identified with residue units, and the
actual order class groups have the asserted cardinalities and cyclicity.
One orientation requirement for the subsequent norm-two boundary theorem
is recorded below. That further theorem is outside this review's scope.

## Scope and evidence

Primary sources:

- [SplitSubmodules.lean](../../Exp7Lean/Exp7Lean/RingClass/SplitSubmodules.lean)
- [RingClass71.lean](../../Exp7Lean/Exp7Lean/RingClass/RingClass71.lean)

The source review also followed the relevant definitions and proofs in
`Order71`, `Split71`, `ClassMap71`, `Relative71`, `FivePowerUnits`,
`SeventyOne`, and `SeventyOneLocal`, together with the pinned Mathlib
definitions of `ClassGroup`, `CommRing.relPic`, and their exact-sequence
and cyclicity APIs. The two primary files were written by another agent;
this reviewer supplied `FivePowerUnits` and finalized `Relative71`.

Successful build logs were inspected for the primary files: 4.2 seconds
for `SplitSubmodules` and 32 seconds for `RingClass71`, with no warnings or
errors from either new module. Those are compilation receipts, not a claim
that this review performed an additional independent `leanchecker` replay.
Consolidated axiom and kernel-replay receipts should be read separately.

Reviewed source SHA-256 digests:

```text
60af7e56eda4cacafe2772ada7d18e323c1717a730dde936bb603d8506c01a3a  SplitSubmodules.lean
94aaed340bf468d43b9243de08a09a45de068177305a6cdf6e21a71d2f6c2ae5  RingClass71.lean
```

No Lean source was modified during this review. Later changes to these
files, and any `NormTwoBoundary71.lean`, require their own review.

## Generic classification

`SplitData` requires commutative rings, two ring homomorphisms jointly
surjecting onto `B × B`, and the statement that the actual subring `R` is
their equalizer. These requirements are sufficient for the conclusion.
There is no assumed class number, group cyclicity, finiteness, local
freeness, or enumeration certificate.

The defined submodule is

\[
L(u)=\{x\in A:\operatorname{left}(x)=u\operatorname{right}(x)\}.
\]

The proof establishes the actual multiplication identity
`line u * line v = line (u * v)`. Its reverse inclusion explicitly accounts
for the common kernel: lifting `(u,1)` and `(u⁻¹,1)` gives a decomposition
of a kernel element into two products belonging to the required submodule
product. Thus the proof does not silently replace submodule multiplication
by an operation on residue labels.

For surjectivity of the classification, both projections of an invertible
submodule are proved surjective. The inverse submodule then forces a
single unit slope. The common-kernel containment proves equality with the
whole inverse image of that slope. Injectivity uses joint surjectivity on
the pair `(u,1)`. These arguments justify `SplitData.unitsEquiv` for the
actual submodule unit group.

## Arithmetic meaning of the assembled groups

`K71Order.order f` is the concrete subring of `OK 71` whose imaginary
coordinate is divisible by `f`. Its conductor is proved to be `f*OK 71`.
`K71Split.splitData n` uses the actual conjugate reductions modulo `5^n`;
their common kernel is the conductor and their equalizer is precisely
`order (5^n)`.

`CommRing.relPic R A` is definitionally the kernel of
`CommRing.Pic.mapAlgebra R A`. Accordingly, `kernelCoordinates` identifies
the kernel of actual Picard base change along the order inclusion.
The ambient units are proved to be exactly `±1`, so their principal
submodule image is trivial; no global-unit quotient was omitted.

The full cardinality formula uses the separately proved surjectivity of
this same Picard base-change map. In `ClassMap71`, multiplication identifies
the tensor base change of the explicit invertible ideal with its actual
extended submodule. This avoids assuming that the maximal order is flat
over the nonmaximal order, or merely assuming naturality of two different
class-group constructions.

Mathlib's `ClassGroup R` is the group of invertible fractional ideals modulo
principal fractional ideals for a domain. Its `equivPic` requires no
Dedekind-domain instance. This is the appropriate ideal class group for
the nonmaximal orders appearing here.

## Levels, cardinality, and cyclicity

The two indexing conventions are consistent:

| Conductor | Relative-kernel cardinality | Full class-group cardinality |
|---|---:|---:|
| `5^n` | `φ(5^n)` | `7*φ(5^n)` |
| `5^(n+1)` | `4*5^n` | `28*5^n` |
| `1` | `1` | `7` |
| `5` | `4` | `28` |
| `25` | `20` | `140` |

At level zero, `ZMod 1` is the zero ring and its unit group has one element;
the generic theorem allows this case. The positive conductor `5^n` never
invokes a common-fraction-field assertion at conductor zero. The displayed
positive `Nat.card` values also rule out an infinite-group interpretation.

Cyclicity uses a cyclic kernel, the proved cyclic maximal-order group of
order seven, actual surjectivity, and coprimality of `4*5^n` with seven.
Mathlib's theorem requires an abelian source group, and the Picard group
supplies that hypothesis. The inference would not hold for arbitrary
nonabelian extensions, but no such extension is used here.

## Orientation to preserve in the next boundary theorem

The current coordinate convention sends a residue unit `u` to the class
of `L(u)`, with the first root reducing to `12` modulo `25`. The arithmetic
ratio is

\[
u=\sigma(\alpha)/\bar\sigma(\alpha),\qquad\alpha=10+\omega,
\]

and reduces to `3` modulo `25`. Hence `kernelGenerator` is the class of
`L(u)` and has the asserted full kernel order.

For the chosen norm-two ideal, the forthcoming boundary calculation must
track the inverse. If its seventh power is identified with
`(α)OK71 ∩ R`, multiplication by `α⁻¹` identifies the represented module
with

\[
\{z\in OK71:\alpha z\in R\}=L(u^{-1}).
\]

Therefore, with these conventions, the seventh power of the norm-two
class corresponds to `kernelGenerator⁻¹`. The existing cardinality and
cyclicity theorems do not assert this boundary identity, so they are
unaffected. At conductor `25`, the two slopes are `3` and `17`, respectively.

## Limits of the reviewed conclusion

The current assembly proves the actual class number `140` and cyclicity
at conductor `25`, as well as the full five-power family. It does not yet
identify the specific norm-two class as a generator of the full group,
identify a computed CM graph with that class-group action, or connect the
computed theta coefficients to the arithmetic theta function. Those
claims must use additional proved interfaces; cardinality and abstract
cyclicity alone do not provide them.

No `sorry`, `native_decide`, `unsafe`, or custom axiom declaration occurs
in the reviewed primary sources or the new ring-class modules inspected.
This source inspection supplements, and does not replace, the consolidated
axiom audit of the compiled declarations.
