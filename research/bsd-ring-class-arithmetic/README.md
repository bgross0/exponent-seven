# Actual ring-class arithmetic for the discriminant -71 BSD pilot

This development proves the finite ring-class groups used by the original
E389 pilot from the actual quadratic orders and their invertible ideals.
It continues the maximal-order result in
[PR #9](https://github.com/bgross0/exponent-seven/pull/9).

Verification passed on **2026-11-28**: **166 exported theorems** passed the
axiom audit, and all **25 project modules** in their import closure passed
serial kernel replay. The 12 new proof modules and generated theorem
inventory are accompanied by the exact source/object hashes and logs in
[verification/receipt.json](verification/receipt.json).

The source uses the native exponent-seven pin: Lean **4.37.0-rc1**, Mathlib
**31ce06eaadf4a200c0e1407c5f10953cf606b8f8**. The existing BSD package uses
Lean 4.36.0, so direct integration requires a source port or toolchain
migration and rebuild.

## The actual objects and results

Write

\[
\mathcal O=\mathbb Z[\omega],\qquad \omega^2=\omega-18,
\qquad R_f=\mathbb Z+f\mathcal O.
\]

The implementation is the existing `Exp7.OK 71`, and `K71Order.order f`
is its concrete subring whose imaginary coordinate is divisible by `f`.
The new proofs identify its conductor with the ideal `f*O`. For positive
`f`, they identify its additive index with `f`, give its quadratic
presentation with discriminant `-71*f^2`, and identify its fraction field
with that of `O`. The Lean index theorem also covers `f=0` using Mathlib's
natural-valued convention that an infinite index is recorded as zero;
every conductor in the five-power tower is positive.

For every natural number `n`, the actual groups satisfy

\[
\#\operatorname{Cl}(R_{5^n})=7\varphi(5^n).
\]

At positive levels, the specified ideal
`J_(5^(n+1)) = (2,5^(n+1)*omega)` generates the whole class group and has
order

\[
\operatorname{ord}([J_{5^{n+1}}])
=\#\operatorname{Cl}(R_{5^{n+1}})=28\cdot5^n.
\]

In particular, the conductor-25 ring-class group has **140 elements**, with
this actual ideal class as a proved generator. `normTwoCoordinates n` is
an explicit multiplicative equivalence from `Multiplicative (ZMod
(28*5^n))` to this class group, sending the additive residue one to the
specified class.
These are the class groups of invertible fractional ideals modulo
principal ideals, as defined by Mathlib. No Dedekind-domain instance is
assumed for a nonmaximal order. Mathlib's proved equivalence with the
Picard group transports the corresponding module calculations.

| Conductor | Relative kernel | Full class group |
|---|---:|---:|
| 1 | 1 | 7 |
| 5 | 4 | 28 |
| 25 | 20 | 140 |
| 125 | 100 | 700 |
| `5^(n+1)` | `4*5^n` | `28*5^n` |

The central statements are in
[RingClass71.lean](../../Exp7Lean/Exp7Lean/RingClass/RingClass71.lean):
`kernelCoordinates`, `kernel_card_totient`, `kernel_card`,
`kernelGenerator_order`, `class_number_totient`, `class_number`,
`class_number_25`, and `class_group_cyclic`.
The named-generator results are `twoClass_order`, `twoClass_generates`,
`normTwoCoordinates`, and `normTwoCoordinates_one` in
[NormTwoBoundary71.lean](../../Exp7Lean/Exp7Lean/RingClass/NormTwoBoundary71.lean).

## How the proof reaches the actual class group

### Compatible local arithmetic at every power of five

[FivePowerUnits.lean](../../Exp7Lean/Exp7Lean/RingClass/FivePowerUnits.lean)
constructs a single five-adic root of `X^2-X+18` reducing to 12 modulo 25,
using the proved Hensel lemma. Its reductions give compatible algebra
homomorphisms from `O` at every level. For the already proved principal
generator

\[
\alpha=10+\omega,\qquad (2,\omega)^7=(\alpha),\qquad N(\alpha)=128,
\]

the actual ratio

\[
u_n=\sigma_n(\alpha)/\bar\sigma_n(\alpha)
\in(\mathbb Z/5^n\mathbb Z)^\times
\]

is compatible under reduction and generates the entire local unit group
at every positive level. The proof starts with `u_2=3` and
`u_2^4=1+5` modulo 25, then uses Mathlib's proved principal-unit order
theorem. Thus `orderOf (ratioAt (n+1)) = 4*5^n` is an all-level theorem,
not an extrapolation from a finite sample.

### The actual conductor square

[Split71.lean](../../Exp7Lean/Exp7Lean/RingClass/Split71.lean) proves that
the two conjugate residue maps jointly surject onto
`ZMod (5^n) × ZMod (5^n)`, their common kernel is the conductor, and their
equalizer is exactly `R_(5^n)`. The difference of the roots is a unit
because its square is `-71`.

[SplitSubmodules.lean](../../Exp7Lean/Exp7Lean/RingClass/SplitSubmodules.lean)
proves a general classification for such a split conductor square. The
invertible `R`-submodules of `O` are precisely

\[
L(u)=\{z\in\mathcal O:\sigma(z)=u\bar\sigma(z)\},
\qquad u\in(\mathbb Z/5^n\mathbb Z)^\times.
\]

The proof establishes the actual submodule identity `L(u)*L(v)=L(u*v)`,
including the common-kernel contribution, and proves both uniqueness and
exhaustion. It does not assume a class number, cyclicity, finiteness, or an
enumeration certificate.

### The actual relative Picard kernel and quotient

[Relative71.lean](../../Exp7Lean/Exp7Lean/RingClass/Relative71.lean)
proves that the only units of `O` are `±1`, which already lie in every
`R_f`. The ambient-unit contribution to Mathlib's relative Picard exact
sequence is therefore trivial. Combining that sequence with the explicit
submodule classification gives

\[
(\mathbb Z/5^n\mathbb Z)^\times
\simeq
\ker\bigl(\operatorname{Pic}(R_{5^n})
\longrightarrow\operatorname{Pic}(\mathcal O)\bigr).
\]

[ClassMap71.lean](../../Exp7Lean/Exp7Lean/RingClass/ClassMap71.lean)
constructs the actual invertible ideal `J_f=(2,f*omega)` for odd `f`,
proves its invertibility by `J_f*conjugate(J_f)=(2)`, and proves that its
extension is the already verified maximal-order generator. It proves
surjectivity for both actual class-group extension and actual Picard base
change. The Picard proof explicitly identifies tensor base change with
the extended ideal; it does not assume that `O` is flat over `R_f`.

The proved maximal-order class number is seven. Counting the kernel and
quotient now gives the displayed ring-class numbers. Cyclicity follows
from a cyclic kernel and cyclic quotient of coprime orders in an abelian
group.

The same module also proves the naturality square between actual
`ClassGroup.map` and actual `Pic.mapAlgebra`. Consequently
[Kernel71.lean](../../Exp7Lean/Exp7Lean/RingClass/Kernel71.lean) supplies
the complete short exact sequence on the actual ideal class groups:

\[
1\longrightarrow(\mathbb Z/5^n\mathbb Z)^\times
\longrightarrow\operatorname{Cl}(R_{5^n})
\longrightarrow\operatorname{Cl}(\mathcal O)\longrightarrow1.
\]

`short_exact` includes boundary injectivity, equality of its image with
the actual extension kernel, and extension surjectivity. Naturality is
proved on fractional-ideal representatives using the common fraction
field and tensor base change, rather than asserted as a hypothesis.

## The actual norm-two generator and compatible quotient labels

[NormTwoIndex71.lean](../../Exp7Lean/Exp7Lean/RingClass/NormTwoIndex71.lean)
proves an explicit isomorphism `R_f/J_f ≃+* ZMod 2` for every `f`.
Thus the selected ideal has actual additive index and quotient-cardinality
norm two. It is prime and maximal; at odd conductor it is invertible and
coprime to its conjugate. No inappropriate `Ideal.absNorm` or
Dedekind-domain instance is used for the nonmaximal order.

The boundary module proves the exact contraction identity

\[
J_{5^n}^{\,7}=(\alpha\mathcal O)\cap R_{5^n}.
\]

Multiplication by `alpha` gives an actual linear equivalence from
`L(u_n^-1)` to this seventh-power ideal. The class-group/Picard equivalence
then proves that `[J]` to the seventh power is the inverse of the named
relative-kernel generator. Its order is `4*5^n` at conductor `5^(n+1)`.
The image of `[J]` in the maximal-order group has order seven, so the
coprimality argument and the already proved full class number show that
`[J]` itself has order `28*5^n`. This proves generation by the specified
ideal, with no inference from abstract cyclicity alone.

[Transitions71.lean](../../Exp7Lean/Exp7Lean/RingClass/Transitions71.lean)
proves that extension along each inclusion of odd-conductor orders sends
`J_g` to `J_f`. Its `levelTransition` uses Mathlib's actual
`ClassGroup.map`, and `levelTransition_class` proves that the selected
classes are compatible throughout the five-power tower.

The orientation of the relative kernel is fixed by `L(u)` above. For the
seventh power of the norm-two class, division by `alpha` yields `L(u_n^-1)`.
Thus the local ratio and the principalization boundary have inverse
orientations. Modulo 25 their slopes are respectively 3 and 17. This
convention must be preserved when identifying a CM graph with powers of
the selected ideal class.

[Tower71.lean](../../Exp7Lean/Exp7Lean/RingClass/Tower71.lean) proves that
these coordinates turn actual ideal extension into residue reduction.
It also defines the surjective map

\[
\operatorname{Cl}(R_{5^{n+1}})\longrightarrow\mathbb Z/5^n\mathbb Z,
\qquad [J]\longmapsto1,
\]

and proves that its kernel has 28 elements. The induced quotient
equivalence and compatibility with every level transition are explicit.
These are group-theoretic quotients of the actual ideal class groups;
their Galois/CM interpretation is a further arithmetic identification.

At conductor 25, this gives **five fibers of 28 classes** with a specified
cyclic labeling. The kernel of this five-primary quotient has size 28;
the kernel of extension to the maximal order instead has size 20.
The code and statements keep these two maps distinct.

## Relation to the BSD goal

The original pilot is

\[
E_{389}: y^2+y=x^3+x^2-2x,\qquad
K=\mathbb Q(\sqrt{-71}),\qquad p=5.
\]

This work supplies the actual ring-class arithmetic beneath the proposed
finite CM/theta calculation. In particular, the number 140 at conductor
25 now follows from Lean proofs about the actual order and Picard/class
groups. It is no longer supplied merely by a computational group label
or class-number formula outside Lean.

The remaining arithmetic identification still requires proving that the
computed polynomial roots and isogeny graph are the actual CM points with
this ideal-class action; that the supplied quaternionic values are the
required CM evaluations; and that the resulting arithmetic theta tower
has the claimed normalization and compatibility. The theta-to-Selmer and
Kummer/Sha theorems needed for the terminal BSD pilot are further
obligations. This ring-class result makes no terminal BSD claim.

No GRH assumption, exponent-seven classification, known-field table, or
unproved ring-class cardinality is used in the new arithmetic statements.

## Verification and coordination

The consolidated verifier is
[verify.py](verify.py). From the repository root:

```sh
python3 research/bsd-ring-class-arithmetic/verify.py --lake /absolute/path/to/lake
```

It checks the pinned toolchain and Mathlib revision, builds with source
rehashing, audits every exported theorem against the allowed axioms
`propext`, `Classical.choice`, and `Quot.sound`, and runs `leanchecker`
separately for every project module in the import closure. The replay
uses the pinned compiled Mathlib dependencies; it is not a fresh replay
of all Mathlib. Source/object hashes and command logs are recorded in
[verification/receipt.json](verification/receipt.json). The final run
completed all 28 commands successfully; total command time was 138.124
seconds. The new sources contain no placeholders, custom axioms,
`native_decide`, or unsafe declarations.

The [source review](REVIEW.md) records the generic-classification and
ring-class-assembly review, including its scope and orientation finding.
The [boundary review](BOUNDARY_REVIEW.md),
[kernel review](KERNEL_REVIEW.md), and [tower review](TOWER_REVIEW.md)
record the separate reviews of the completed arithmetic interfaces.
Each review identifies its authoring overlap and pins the reviewed
source hashes; these reviews supplement the Lean verification.

The [handoff](HANDOFF.md) lists the exact theorem interfaces and the
remaining CM action and theta-identification obligations.

Development is on `bsd-ring-class-foundations`, based on PR #9's
`bsd-class-group-seven` commit `21249a546408f0b82a28f399dc8d0bfda4fa0531`.
This work does not modify the independent height-60 Haar-correlation
proof or `proof-complexity-lab`.
