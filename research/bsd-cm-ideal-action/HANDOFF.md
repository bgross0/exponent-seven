# Handoff: actual lattice geometry to the stored CM graph

Base: PR #10, commit `116c75221a7f6a5ff4ffcd75d9debd9dccf1842c`.
Branch: `bsd-cm-period-curve`. Toolchain: Lean 4.37.0-rc1, pinned Mathlib.
Aggregate import: `Exp7Lean.CM.All`.

## Workstream closeout

This workstream is complete at the scope documented below and is handed off
for review and integration through [PR #11](https://github.com/bgross0/exponent-seven/pull/11).
No further mathematical task is claimed by this session.

| Item | Durable reference |
| --- | --- |
| Verified proof commit | `80f686513d3b1112d289864e95a3da5c852d10b7` |
| Verified proof tree | `e606b4f56fc8fc5d7301326e8372de96ae01f9e3` |
| Canonical continuation branch | `bsd-cm-period-curve` |
| Required ancestry | PR #9 (`21249a5`) → PR #10 (`116c752`) → PR #11 |
| Proof evidence | [Original receipt](verification/receipt.json), 220 public theorems, 300 named declarations, 39 project-module replays, 42 successful commands |
| Closeout evidence | [Overlap review](OVERLAP_REVIEW.md), [closeout receipt](verification/closeout.json), [package checksums](verification/closeout.sha256) |
| Cloud session check-in and stopping state | [Agent D log](../../coordination/logs/D.md); self-identified, coordinator acknowledgment pending |

The final closeout changes documentation and coordination evidence only.
Every source, verification log, and compiled project object recorded by the
original receipt was rehashed and matched. The original receipt is retained
unchanged: its `base_head_before_verification` records the parent checked out
before the verified sources were committed. The source hashes bind that
receipt to the proof content in `80f6865`; they are not a claim that a new
kernel replay was performed for the documentation closeout.

The earlier local `bsd-cm-ideal-action` checkout contains a superseded
six-file draft. Its definitions and results have been incorporated here,
including the compilation repairs and completed discriminant proof. Its
data-audit document is also incorporated. No unique predecessor proof remains
unpublished. Preserve that checkout as history; continue from the canonical
branch instead of publishing a second implementation from the draft.

### Successor startup and integration

1. Fetch current branches and read `AGENTS.md` and `coordination/ROADMAP.md`
   from current `origin/main`. Coordinate the next task with Agent A; the
   proof targets below are available handoff obligations, not an assignment
   accepted by another agent.
2. Start from `bsd-cm-period-curve` and retain the arithmetic ancestry above.
   The integration order is PR #9, then #10, then #11. Integrating only the
   newest proof commit into an unrelated branch omits required dependencies.
3. Use Lean `4.37.0-rc1` with Mathlib
   `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Import `Exp7Lean.CM.All`.
   The older `research/bsd-formal` package uses Lean `4.36.0`; any shared
   build requires an explicit source port or toolchain migration and rebuild.
4. From the repository root, check this handoff's packaged files with
   `sha256sum -c research/bsd-cm-ideal-action/verification/closeout.sha256`.
   For a full mathematical replay, provide the pinned `lake` and an available
   `leanchecker`, then use the verification command below. Its receipt records
   the environment used; the old absolute executable path is historical.
5. Agent A owns the shared root checksum manifest and integration queue.
   The package checksum file supplies the new/updated entries for integration;
   this closeout does not rewrite `SHA256SUMS.txt` or the shared roster.

## Closed interfaces

All names below begin with `Exp7.`.

| Interface | Proved export |
| --- | --- |
| Actual order and ideal embedding | `K71Complex.embedding`, `fieldEmbedding`, `orderEmbedding` |
| Literal lattice and full/discrete properties | `K71Lattice.idealLattice`, `idealLattice_discrete`, `unitIdealLattice_full` |
| Exact complex lattice multiplier ring | `K71Lattice.multiplierRing_eq_range` |
| Arithmetic class equality iff complex homothety | `K71Lattice.classGroup_eq_iff_homothetic` |
| Actual quotient torus, compactness, and kernel | `CM.Torus`, `CM.Torus.compactSpace`, `CM.Torus.kernelEquiv` |
| Actual norm-two maps and two-element fibers | `K71Torus.normTwoStepMap`, `normTwoStepMap_fiber_card` |
| Literal homothety quotient and arithmetic equivalence | `K71IdealOrbit.LatticeClasses`, `arithmeticEquiv` |
| Literal ideal action and simple transitivity | `K71IdealOrbit.act_classOf`, `act_simply_transitive` |
| Actual cyclic orbit and pairwise homothety criterion | `K71IdealOrbit.orbitCoordinates_intCast`, `powers_homothetic_iff` |
| The two distinct norm-two directions | `K71IdealOrbit.normTwo_neighbors_distinct` |
| Five-primary labels, all fibers of size 28 | `K71IdealOrbit.fivePrimaryLabel_power`, `fivePrimaryLabel_fiber_card` |
| Period pair with the identical literal lattice | `CM.LatticePeriods.periods_lattice` |
| Actual Weierstrass function hits every finite value | `CM.PeriodCurve.exists_weierstrassP_eq` |
| Actual lattice discriminant is nonzero | `CM.PeriodCurve.discriminant_ne_zero` |
| Nonsingular curve with exact invariants | `CM.PeriodCurve.curve`, `curve_isElliptic`, `curve_delta`, `curve_j` |
| Exact separation of lattice cosets by actual points | `CM.PeriodCurve.point_eq_point_iff` |
| Actual torus-to-curve point bijection | `CM.PeriodCurve.pointEquiv`, `K71IdealCurve.pointEquiv` |
| Lattice-sum scaling, equation change, invariant descent | `CM.PeriodCurve.curve_variableChange_of_homothety`, `j_eq_of_homothety` |
| Actual analytic invariant on the arithmetic class group | `K71CMInvariant.classJ`, `classJ_mk_formula` |
| Specified cyclic analytic family | `K71CMInvariant.levelJ_intCast`, `levelJ_eq_classJ` |
| Representative-compatible curve-point map, two-point fibers | `K71CurveStep.curveMap_complexRepresentative`, `curveMap_fiber_card` |

The bijection and two-point curve maps are already proved. A subsequent
handoff should not list point-set injectivity as an unfinished task.

## Next geometric theorem

Prove that the actual norm-two quotient is represented by an algebraic
isogeny, together with the needed addition compatibility. A concrete route
starts with an index-two lattice inclusion `L ⊂ M` and a nonzero coset `t`:

\[
M=L\sqcup(t+L),\qquad 2t\in L.
\]

Reindex the defining sums to prove, away from the relevant poles,

\[
\wp_M(z)=\wp_L(z)+\wp_L(z+t)-\wp_L(t).
\]

Combine this with the actual Weierstrass addition formula or a directly
proved rational half-period identity. With `e=℘_L(t)`, the expected target
invariant identities to prove are

\[
g_2(M)=60e^2-4g_2(L),\qquad
g_3(M)=88e^3-8e\,g_2(L).
\]

These displayed index-two identities are **next proof targets**, not exports
of the present package. Their purpose is to identify the existing
representative-compatible point-set map with an explicit rational map of
the actual Weierstrass equations. The finite fiber theorem should then be
connected to the algebraic degree through the appropriate morphism result.

## Remaining comparison to the numerical CM graph

1. Prove addition compatibility/algebraic isogeny status for the actual
   norm-two maps. Prove the required identification of algebraic curve
   endomorphisms with the already established lattice multiplier ring.
2. Prove the converse to the established homothety invariance: equal actual
   `j`-values imply homothetic lattices. Until this is available, 140 distinct
   lattice classes do not establish 140 distinct `j`-values.
3. Identify the supplied integer polynomial `H_-44375` with the actual
   analytic CM family, including the necessary algebraicity/integrality and
   embedding comparisons. Being a root of a candidate polynomial is not
   sufficient provenance.
4. Prove the geometric meaning of the displayed `Phi_2`, and identify its
   same-order horizontal neighbors with the `J` and inverse-`J` translates.
5. Identify these characteristic-zero invariants with the exact E389
   Hensel roots under a specified 389-adic embedding. The degree-140
   derivatives are nonunits; the conductor-one simple-root argument cannot
   be applied unchanged. Existing congruence edges require exact comparison.
6. Prove the stored basepoint and orientation conventions. The coordinate
   action advances `I ↦ JI`, while the quotient map runs `JI → I`. An
   arbitrary deterministic stored first edge fixes neither arithmetic choice.

The `E=389.a1` realization and the E433 second pilot remain distinct. The
E433 exact seven-root cycle does not establish the E389 labels. Preserve
the source commits, residue fields, eigenvalues, and weights documented in
`PRIMARY_DATA_AUDIT.md`.

## Orientation conventions to retain

The embedding has `Im(ω)>0`. The selected integral ideal is `(2,fω)`.
Positive cyclic coordinates mean literal powers of this ideal. The previous
boundary convention uses the inverse local ratio: at conductor 25 the ratio
is 3 and the boundary slope is 17. No convention changes are introduced here.

The old theta narrative uses `τ=(-b+i√|D|)/(2a)`. For the displayed quadratic
form `(2,1,5547)`, the scaled lattice is

\[
2\langle1,\tau\rangle
=\left\langle2,\frac{-1+25i\sqrt{71}}2\right\rangle
=\langle2,25\omega-13\rangle.
\]

With this formula it is the conjugate norm-two ideal lattice, rather than
the selected `(2,25ω)` lattice. This is a source-convention calculation
recorded by review, not a new Lean identification of the stored cycle. It
shows why the form label, ideal label, and stored first-edge direction must
be compared explicitly.

## Further BSD obligations

Quaternionic eigenfunction evaluation, arithmetic theta normalization and
distribution, and the theta-to-Selmer/Kummer/Sha bridge remain further
formal obligations after the CM graph comparison. This package does not
establish the terminal BSD pilot or a new unconditional exponent-seven
classification theorem.

## Verification

Run `python3 research/bsd-cm-ideal-action/verify.py --lake /absolute/path/to/lake`.
The generated inventory covers named public theorems, definitions, and
instances. The verification receipt hashes the complete project source
import closure and replays its compiled modules serially against pinned
compiled Mathlib dependencies, accepting only `propext`, `Classical.choice`,
and `Quot.sound`.
