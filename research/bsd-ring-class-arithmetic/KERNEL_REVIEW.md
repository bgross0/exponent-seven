# Review of actual class-group naturality and kernel exactness

Date: 2026-11-28.

**Result:** the new naturality proof compares the actual fractional-ideal
extension with actual Picard base change. `Kernel71` transports the kernel
using that proved square, with no assumed naturality, assumed exactness,
or circular dependence on the resulting kernel theorem. The completed
README's arithmetic claims match the inspected Lean signatures.

## Scope and source identity

Primary reviewed sources:

- [ClassMap71.lean](../../Exp7Lean/Exp7Lean/RingClass/ClassMap71.lean),
  especially its common-fraction-field naturality construction.
- [Kernel71.lean](../../Exp7Lean/Exp7Lean/RingClass/Kernel71.lean), including
  the concrete boundary map and complete short exact sequence.

The source owner confirmed successful builds and froze both files before
their hashes were recorded. The compiled signature and axiom inventory in
[axioms-and-signatures.log](verification/axioms-and-signatures.log) was also
inspected. No Lean source was edited during this review.

```text
92e8d0166c1c90ce480b12ef316a147f518f9acc15249ae695820abd9ed261f3  ClassMap71.lean
cca3dc32a2f320edce5e4796e1da7b11e6a170465169db77321c7fb950317565  Kernel71.lean
```

This supplements the earlier [assembly review](REVIEW.md). The additional
named-generator and tower claims in the README were checked against
`NormTwoBoundary71`, `NormTwoIndex71`, `Transitions71`, and `Tower71`.
Full reproduction status and module replay evidence belong to the
consolidated verification receipt, not to this source-review document.

## Naturality is proved on actual representatives

`K71ClassMap.extend f` is Mathlib's `ClassGroup.map` applied to the actual
subring inclusion `order f → OK 71`. The other map is
`CommRing.Pic.mapAlgebra (order f) (OK 71)`, defined by tensor base change.
Neither map is replaced by an arbitrary isomorphism of finite cyclic
groups.

The comparison proceeds through three proved identifications:

1. `canonical_span_eq_extended` compares the two maps from the original
   fraction field into a common fraction field. They agree on the base
   ring by the scalar-tower law, so localization uniqueness makes them
   equal. Their scalar spans are consequently the same extended
   fractional ideal.
2. `invertible_baseChange_equiv` identifies tensor base change of an
   invertible fractional module with that actual scalar span. Injectivity
   uses flatness of the invertible module and of the fraction-field
   localization. It does **not** assume flatness of the larger order over
   the smaller one.
3. `equivPic_extendedHom` applies these identifications to a fractional
   ideal representative of an arbitrary class. Transport between fraction
   fields is itself justified by a linear equivalence of the represented
   modules.

Specialization gives the exact compiled statement:

```lean
equivPic_extend (f : ℕ) (hf : f ≠ 0)
    (c : ClassGroup (K71Order.order f)) :
  ClassGroup.equivPic (OK 71) (extend f c) =
    CommRing.Pic.mapAlgebra (K71Order.order f) (OK 71)
      (ClassGroup.equivPic (K71Order.order f) c)
```

The only extra arithmetic condition is `f ≠ 0`. It supplies the previously
proved common fraction field of the actual orders. The application at
`f = 5^n` discharges this condition for every natural `n`, including zero.
No class number, cyclicity, CM interpretation, or exactness hypothesis
occurs in this statement or its proof.

## The actual kernel and boundary

`kernelPicEquiv f hf` restricts `ClassGroup.equivPic (order f)` to
`(extend f).ker`. Its forward membership proof uses naturality and the
condition `extend f c = 1`. Its inverse uses naturality and injectivity of
the maximal-order `ClassGroup.equivPic`. The inverse laws are the ordinary
inverse laws of this same equivalence. This proves an identification of
the actual kernels, not just equality of their cardinalities.

The residue-unit coordinates on the Picard kernel are then transported
through `kernelPicEquiv.symm`. The resulting `boundary n` lands in the
actual class group of `order (5^n)`. The pointwise theorem
`equivPic_boundary` confirms that its image remains the previously
specified residue line `L(u)`; transport introduces no inversion.

The following compiled results have only their displayed level or class
arguments, with no extra arithmetic assumptions:

| Statement | Meaning |
|---|---|
| `boundary_injective n` | Distinct residue units give distinct boundary classes. |
| `boundary_range n` | The image is exactly `(extend (5^n)).ker`. |
| `extend_eq_one_iff n c` | An actual class principalizes precisely when it is a boundary class. |
| `kernel_card_totient n` | The actual extension kernel has `φ(5^n)` elements. |
| `short_exact n` | Boundary injectivity, middle exactness, and extension surjectivity all hold. |

Thus the sequence

\[
1\longrightarrow(\mathbb Z/5^n\mathbb Z)^\times
\longrightarrow\operatorname{Cl}(R_{5^n})
\longrightarrow\operatorname{Cl}(\mathcal O)
\longrightarrow1
\]

is a proved sequence of the actual groups and maps. The dependency chain
is one-way: representative-level naturality precedes `Kernel71`; the
former does not import or assume the latter's kernel theorem.

## README claims and the two different kernels

The updated README now reports the named norm-two generator, its compatible
cyclic coordinates, the actual short exact sequence, and the five-primary
quotient. Those claims correspond to proved declarations, not merely to
the earlier abstract cyclicity result.

At conductor 25, the two maps have distinct targets and distinct kernels:

| Actual map from the 140-element class group | Target order | Kernel order |
|---|---:|---:|
| Extension to `ClassGroup (OK 71)` | 7 | 20 |
| `fivePrimaryCoordinate 1` | 5 | 28 |

The README distinguishes these correctly. Its statement about five fibers
of 28 classes follows from the proved surjectivity and kernel cardinality
of the second homomorphism. The chosen ideal class maps to the additive
residue one, fixing the finite cyclic labels.

The inverse orientation identified in the earlier review is now handled
by `inverseLineEquivSeventh`, `twoClass_seventh_pic`, and
`twoClass_seventh_kernel`: division by `alpha` gives `L(u⁻¹)`, while the
kernel coordinates themselves retain the convention `u ↦ [L(u)]`.
No sign reversal is hidden in the new kernel transport.

The review requested, and the README now includes, the conductor-zero
qualification: the finite additive index equals `f` for positive `f`.
Lean's natural-valued index uses zero for the infinite-index inclusion at
`f = 0`. Every five-power conductor in the main results is positive, so
this corrected prose distinction affects no theorem.

The README expressly leaves CM/Galois interpretation, identification of
the computed CM evaluations, arithmetic theta normalization, and the
terminal Selmer/BSD implications to subsequent proofs. It makes no claim
that the abstract five-primary quotient already supplies those arithmetic
identifications.

## Proof dependencies

The inspected compiled naturality and kernel statements list only
`propext`, `Classical.choice`, and `Quot.sound` in their axiom audit.
The specialized naturality theorem has the explicit nonzero-conductor
condition above; `short_exact` has only `n : ℕ`. No assumed naturality,
GRH hypothesis, or unproved exact-sequence input is concealed in those
signatures. The consolidated verifier remains the authoritative record
for source hashes, full inventory coverage, and separate kernel replay.
