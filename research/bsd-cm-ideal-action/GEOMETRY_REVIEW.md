# Geometry and claim review

Date: 2026-11-28. Base arithmetic commit: `116c752`.

## Scope and conclusion

This is a source-level review of the mathematical objects, normalization,
orientation, and public claims in `Exp7Lean/Exp7Lean/CM/`. Compilation,
axiom auditing, and kernel replay are recorded separately by `verify.py`.
The reviewer implemented `Parametrization.lean` and `Homothety.lean`; the
remaining modules were reviewed separately from their implementation.

No mathematical normalization or orientation error was found in the
reviewed source. The development establishes literal ideal lattices and
their class-group action, actual nonsingular lattice-sum curves, actual
Weierstrass point-set bijections, genuine descent of their analytic
`j`-invariants, and representative-compatible maps with two-point fibers.
These statements do not yet identify the stored E389 graph with the CM
action. The precise remaining boundaries are listed below.

## Objects and evidence

| Claim | Source evidence and its scope |
| --- | --- |
| The lattices are actual embedded ideals. | `Embedding71.fieldEmbedding` extends the embedding sending `omega` to `(1+i*sqrt(71))/2`. `Lattice71.idealLattice` is the literal image of the given fractional ideal, not an assigned finite label. Its discreteness and full real span are proved. |
| The multiplier ring is the specified order. | `K71Lattice.multiplierRing_eq_range` concerns **all complex scalars** preserving the lattice and identifies them with the embedded `order f`. `multiplier_mem_field` first proves that such a scalar lies in the quadratic field image. This is an exact lattice multiplier-ring theorem. |
| Complex homothety matches arithmetic class equality. | `K71Lattice.classGroup_eq_iff_homothetic` is an equivalence with literal scalar equality of the embedded sets. In `IdealOrbit71`, `arithmeticEquiv` is derived from this relation, and `act_classOf` proves that the action is actual multiplication of ideal representatives. Using an equivalence in `act` therefore does not replace the arithmetic action by an arbitrary graph action. |
| The period-pair choice preserves the original object. | `LatticePeriods.periods_lattice` identifies the chosen period lattice with the original submodule exactly. `PeriodCurve.curve_eq_of_lattice_eq` proves that changing only the period basis cannot change the resulting curve. |
| The cubic is genuinely nonsingular. | `PeriodCurve.exists_weierstrassP_eq` uses the actual Weierstrass function and Liouville's theorem. `cubic_root_simple` uses its differential equation and vanishing orders. `discriminant_ne_zero` then proves the discriminant statement without an assumed CM, uniformization, or ellipticity hypothesis. |
| The point correspondence uses the actual analytic functions. | `Parametrization.point` sends `z` off the lattice to `(wp(z),wp'(z)/2)` and lattice points to infinity. `Uniformization.point_eq_point_iff` proves that equality occurs exactly modulo the literal lattice. Thus `pointEquiv`, and its specialization in `IdealCurve71`, are actual bijections, not bijections obtained by cardinality alone. |
| The invariant descends through actual homotheties. | `Homothety.G_of_homothety` reindexes the defining lattice sums. `curve_variableChange_of_homothety` gives the explicit admissible change of equations. `CMInvariant71.classJ_mk` identifies the descended value with the actual curve's `j` for every representative. |
| The two-point curve maps respect complex representatives. | `CurveStep71.curveMap_complexRepresentative` identifies the map using the same complex number on both sides. `curveMap_fiber_card` transfers the proved two-point torus fibers through the actual Weierstrass bijections. The theorem is about a function on actual curve points; its stronger algebraic properties remain separate. |

The relevant files are under
[`Exp7Lean/Exp7Lean/CM`](../../Exp7Lean/Exp7Lean/CM/).

## Normalization

For each period pair the constructed curve is exactly

\[
y^2=x^3-\frac{g_2}{4}x-\frac{g_3}{4},
\qquad (x,y)=(\wp(z),\wp'(z)/2).
\]

The exported identities are

\[
\Delta=g_2^3-27g_3^2,\qquad c_4=12g_2,\qquad
c_6=216g_3,\qquad
j=\frac{1728g_2^3}{g_2^3-27g_3^2}.
\]

In particular, there is no extra factor of 16 in this discriminant.
If `M=aL`, the proved sum identities give
`g2(M)=a^-4*g2(L)`, `g3(M)=a^-6*g3(L)`, and
`wp_M(a*z)=a^-2*wp_L(z)`, with the analogous cube for `wp'`.
These agree with the equation-level variable change with scalar `a`.

## Orientation

The positive ideal action is `[I] -> [J_f I]`.
The actual inclusion is `J_f I <= I`, so the identity on complex
representatives induces

\[
\mathbb C/\Lambda_{J_f I}\longrightarrow\mathbb C/\Lambda_I.
\]

Thus the map on tori, and the constructed map on curve point sets, runs
from orbit exponent `i+1` to `i`. `normTwo_action_orientation`,
`stepIdeal_levelPower`, and `torusMap_mk` preserve this direction.
The earlier arithmetic inverse-ratio boundary convention is unchanged:
the ratio is 3 modulo 25 and the boundary-line slope is 17.

There is a concrete old-data sign convention still to compare. The
original E389 narrative at commit
`cf84450fb80b673c9b32c5abb71d7e26d4e87957`,
`research/bsd-theta/research/theta-certificate.md`, uses
`tau=(-b+i*sqrt(abs(D)))/(2a)` and cites the generator form
`(2,1,5547)`. Under that displayed lattice convention, multiplying
`<1,tau>` by 2 gives

\[
\left(2,\frac{-1+25\sqrt{-71}}2\right)
= (2,25\omega-13)
= \overline{J_{25}}.
\]

This calculation does not determine the stored deterministic cycle's
first-edge direction. It explains why the old form label cannot simply
be declared to be the new selected ideal `J_25`. Origin, reversal, and
any reciprocity convention must be identified in the eventual graph
comparison theorem.

## Boundaries that must remain explicit

1. **The proved cardinality 140 is a cardinality of ideal-lattice
   homothety classes.** Homothety implies equality of the constructed
   `j`-values, but the converse and injectivity of `classJ` or `levelJ`
   have not been proved. There is not yet a theorem asserting 140 distinct
   complex `j`-values.
2. **The Weierstrass correspondence is a point-set bijection.** It
   preserves zero and negation. Compatibility with the elliptic-curve
   addition law, its analytic/geometric structure, and algebraic morphism
   statements have not been asserted by these modules. A conjugated
   two-point-fiber map alone does not establish a degree-two algebraic
   isogeny.
3. **The exact endomorphism statement remains on the lattice side.**
   `multiplierRing_eq_range` does not yet identify the algebraic
   elliptic-curve endomorphism ring `End(E_I)` with `R_f`, nor classify
   every curve with that endomorphism ring as one of the constructed
   ideal-lattice curves.
4. **The explicit modular polynomial still needs geometric meaning.**
   There is no theorem here relating the actual constructed norm-two
   curve maps or their `j`-values to the displayed `Phi_2` polynomial.
5. **The supplied class polynomial and roots still need comparison.**
   The construction does not yet prove that its actual analytic values
   are precisely the roots of the supplied degree-140 integer polynomial,
   or identify their algebraic/389-adic realizations with the indexed
   certified approximations. The recorded polynomial congruence graph
   cannot supply these missing identifications by itself.
6. **The E389 and E433 pilots remain separate.** The exact seven-root
   E433 polynomial graph is not an E389 realization. The source/data
   distinction and the existing E389 congruence evidence are recorded in
   [PRIMARY_DATA_AUDIT.md](PRIMARY_DATA_AUDIT.md).
7. **The theta and BSD bridges remain further work.** These modules do
   not prove the quaternionic evaluation interpretation, theta
   distribution/normalization, or theta-to-Selmer/Kummer/Sha statements.

No claim reviewed here requires treating a congruence edge as an exact
geometric isogeny or identifying a supplied finite table by a transported
cyclic labeling. Those are the comparisons the next stage must prove.
