# Actual ideal lattices, Weierstrass curves, and the norm-two orbit

This package continues the ring-class arithmetic of PR #10 into the complex
geometry needed for the BSD pilot. Its inputs are the actual conductor orders
and invertible fractional ideals. Its analytic functions are Mathlib's
Weierstrass functions, defined by the lattice sums.

Base: `116c75221a7f6a5ff4ffcd75d9debd9dccf1842c`, branch
`bsd-ring-class-foundations`. Development branch: `bsd-cm-period-curve`.

**Workstream complete; handed off for review and integration in
[PR #11](https://github.com/bgross0/exponent-seven/pull/11).** The verified
proof commit is `80f686513d3b1112d289864e95a3da5c852d10b7`. The final
documentation closeout preserves its proof sources and original verification
receipt. Start with [HANDOFF.md](HANDOFF.md) for the dependency stack,
successor instructions, exact remaining obligations, and stopping state.
[OVERLAP_REVIEW.md](OVERLAP_REVIEW.md) records the branch comparison before
the closeout publication.

The package proves the actual ideal-lattice action and orbit, constructs
nonsingular complex Weierstrass curves, proves the literal Weierstrass
parametrization is a bijection with their points, descends the analytic
`j`-invariant to the arithmetic class group, and constructs the induced
two-point-fiber maps between the actual curve point sets. The comparison
with the stored E389 root graph remains an explicit further theorem.

## 1. The objects are the actual orders, ideals, and complex lattices

Let

\[
K=\mathbb Q(\sqrt{-71}),\qquad
\omega=\frac{1+\sqrt{-71}}2,\qquad
R_f=\mathbb Z+f\mathbb Z[\omega],\qquad J_f=(2,f\omega).
\]

`Embedding71.lean` constructs the embedding into the complex plane with
positive imaginary part. For an actual fractional ideal `I`, `Lattice71.lean`
defines its literal image

\[
\Lambda_I=\iota(I)\subset\mathbb C.
\]

A fractional denominator proves discreteness. For a nonzero ideal, a
contained nonzero integer and the full order lattice prove full real span.
For an invertible ideal, every complex scalar preserving its lattice comes
from the quadratic field, and the multiplier ring is exactly

\[
\{z\in\mathbb C:z\Lambda_I\subseteq\Lambda_I\}=\iota(R_f).
\]

The statement allows arbitrary complex multipliers. The proof first uses
a nonzero lattice element to recover the corresponding fraction-field
element, then cancels the invertible ideal to recover the order.

`classGroup_eq_iff_homothetic` proves that equality in the actual class group
is equivalent to scalar homothety of these literal complex lattices.

## 2. The norm-two action has the actual geometric orbit

`IdealOrbit71.lean` defines `LatticeClasses f` by quotienting the actual
invertible ideals by their complex-lattice homothety relation. The comparison
with `ClassGroup (order f)` is proved from that relation. Literal multiplication
of ideals descends to the class-group action and is simply transitive.

For every `n : ℕ`, the specified positive-level coordinates give

\[
\mathbb Z/(28\cdot5^n)\mathbb Z\;\simeq\;
\{\text{actual ideal lattices for }R_{5^{n+1}}\}/\text{homothety},
\qquad i\longmapsto[\Lambda_{J^i}].
\]

Thus two powers have homothetic lattices exactly when their exponents agree
modulo `28*5^n`, and every ideal-lattice class occurs in this orbit. At
conductor 25 there are **140 distinct lattice homothety classes**. The `J`
and inverse-`J` translates are distinct at every vertex.

The previous five-primary quotient also descends to these lattice classes.
Every quotient label has exactly 28 lattice classes in its fiber. Positive
multiplication by `J` adds one to the label.

## 3. The actual torus maps have two points in every fiber

`Torus.lean` uses the actual additive quotient `ℂ / Λ`. A full discrete lattice
gives a compact Hausdorff quotient. Inclusion of lattices gives a continuous,
surjective additive map, and its kernel is identified with the literal
quotient of the larger lattice by the smaller one.

`Torus71.lean` specializes this to

\[
q_I:\mathbb C/\Lambda_{J_fI}\longrightarrow\mathbb C/\Lambda_I,
\qquad [z]\longmapsto[z].
\]

The invertible-module index calculation proves that every fiber has exactly
two points. For the order ideal itself, the kernel is explicitly identified
with `ZMod 2`, and its nonzero element is represented by the complex number
one.

The directions are fixed by these definitions: positive ideal multiplication
goes `I ↦ J_f I`, while the inclusion quotient map goes **from `J_f I` to `I`**.
Along the power orbit, its source exponent is `i+1` and its target exponent
is `i`.

## 4. The lattice sums produce a nonsingular elliptic curve

`Periods.lean` chooses an integer basis of any literal full complex lattice.
The period pair obtained from this basis has exactly the original lattice.

For an arbitrary period pair `L`, `Weierstrass.lean` proves

\[
g_2(L)^3-27g_3(L)^2\ne0.
\]

The proof establishes finite-value surjectivity of the actual `℘` function.
If a complex value were omitted, the reciprocal of the shifted function
would extend analytically across the lattice, have compact periodic range,
and be constant by Liouville's theorem. Its values give a contradiction.

Next suppose the cubic `4X³-g₂X-g₃` had a repeated root `a`. Surjectivity gives
an off-lattice point where `F=℘-a` vanishes. The meromorphic identity theorem
shows its order `m` is finite, and analyticity gives `m≥1`. The differential
equation factors as

\[
(F')^2=F^2(4F+12a).
\]

The left side has order `2m-2`; the right side has order at least `2m`.
This excludes the repeated root and proves the discriminant is nonzero.

`Parametrization.lean` consequently constructs the actual elliptic curve

\[
E_L:\quad y^2=x^3-\frac{g_2(L)}4x-\frac{g_3(L)}4,
\]

with exact invariants

\[
\Delta(E_L)=g_2^3-27g_3^2,\qquad
c_4(E_L)=12g_2,\qquad c_6(E_L)=216g_3,
\qquad j(E_L)=\frac{1728g_2^3}{g_2^3-27g_3^2}.
\]

## 5. The Weierstrass parametrization is a proved bijection

The parametrization uses the actual functions:

\[
z\longmapsto\begin{cases}
\mathcal O,&z\in\Lambda,\\
(\wp_\Lambda(z),\wp'_\Lambda(z)/2),&z\notin\Lambda.
\end{cases}
\]

The cubic differential equation puts the point on the curve. Finite-value
surjectivity of `℘`, together with the oddness of its derivative, gives
surjectivity onto all curve points.

`Uniformization.lean` proves equality of parametrized points exactly when
their arguments differ by a member of the literal lattice. It differentiates
the Weierstrass equation to obtain

\[
\wp''=6\wp^2-\frac{g_2}{2}.
\]

Two translates with the same value and first derivative have difference `D`
satisfying `D''=A D` for an analytic `A`, with zero initial data. A comparison
of vanishing orders proves the difference has zero germ. Meromorphic
continuation carries that equality to a pole, forcing the translation
difference into the period lattice.

This proves the unconditional **bijection of sets**

\[
\psi_I:\mathbb C/\Lambda_I\;\simeq\;E_I(\mathbb C).
\]

It preserves the origin and negation. Compatibility with elliptic-curve
addition remains a separate obligation.

## 6. The actual analytic j-invariant descends to the arithmetic class group

`Homothety.lean` reindexes the literal lattice sums. If `Λ_M=a Λ_L`, it proves
the exact scaling laws for `G`, `g₂`, `g₃`, `℘`, and `℘'`, an explicit
admissible variable change of the Weierstrass equations, and equality of
their actual `j`-invariants.

`CMInvariant71.lean` therefore defines well-defined functions

```lean
def latticeJ (f : ℕ) [NeZero f] : LatticeClasses f → ℂ
def classJ (f : ℕ) [NeZero f] : ClassGroup (order f) → ℂ
def levelJ (n : ℕ) : ZMod (28 * 5 ^ n) → ℂ
```

Evaluation on an ideal class is proved equal to the `j`-invariant of its
actual ideal-lattice curve. Coordinate `i` evaluates the curve belonging to
the actual ideal `J^i`, and the positive-step convention is preserved.

These functions have the proved ideal-class period. The present package
does not prove that the `j`-values are pairwise distinct; that requires the
converse from equal `j`-invariants to homothetic lattices.

## 7. The induced maps between curve point sets have actual two-point fibers

`CurveStep71.lean` defines

\[
E_{J_fI}(\mathbb C)\longrightarrow E_I(\mathbb C)
\]

by composing the inverse source parametrization, the original torus quotient
map, and the target parametrization. The proof identifies each source point
represented by `z` with the target point represented by the same complex
number. Every fiber has exactly two points, and the map preserves infinity
and negation.

The construction is currently a function between actual curve point sets.
Preservation of addition, algebraicity, and isogeny status require their own
theorems. Cardinality of the fibers alone does not prove those properties.

## Verification and integration

The final consolidated run passed:

| Verification item | Result |
| --- | --- |
| New proof/construction modules | 14, plus aggregate and generated inventory |
| Named public theorems | 220 audited |
| All named public declarations | 300 audited |
| Axiom dependencies | Only `propext`, `Classical.choice`, `Quot.sound` |
| Project import-closure kernel replays | 39 passed |
| Verification commands | 42 passed |
| Source integrity | All source hashes stable across verification |
| Compiled-object integrity | All 39 object hashes stable across audit/replay |
| Lean / Mathlib | 4.37.0-rc1 / `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The aggregate entry point is `Exp7Lean.CM.All`. Reproduce the complete
source-hashed build, named public-declaration axiom audit, and serial
project-module kernel replay with:

```sh
python3 research/bsd-cm-ideal-action/verify.py --lake /absolute/path/to/lake
```

The exact declaration inventory, source hashes, toolchain and Mathlib
revision, commands, axiom dependencies, and replay results are in
`verification/receipt.json`. The generated `CM/Checks.lean` includes the
signatures and axiom checks for the named public declarations. The accepted
axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

Kernel replay uses the pinned compiled Mathlib imports. It does not replay
all Mathlib from an empty environment. The native toolchain is Lean
4.37.0-rc1; the older BSD packages on Lean 4.36.0 need a source port or a
migration and rebuild.

See `HANDOFF.md` for the remaining geometric and arithmetic comparison
theorems, `GEOMETRY_REVIEW.md` for semantic and orientation review, and
`PRIMARY_DATA_AUDIT.md` for the distinct E389/E433 source data.
