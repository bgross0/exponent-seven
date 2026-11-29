# Reusable CM and local arithmetic proof bridges

This work composes existing verified period and ideal-lattice results with
TauCeti's elliptic-curve interfaces. The projects are isolated from the shared
`Exp7Lean` imports and dependency files. All mathematical hypotheses remain
visible in the exported Lean declarations.

## Verification status

The pure batch is accepted at source commit
`10b4b1b1119dd49b87e1477c7883927d9d10a459` by
[run 46221538095](https://github.com/bgross0/exponent-seven/actions/runs/46221538095).
It checks 26 new bridge theorems and rechecks the 24 existing period-seed
theorems. The complete CM point-map batch is accepted at source commit
`07b2e004244cb417ddc3b9cf545f3cec5a713b9e` by
[run 46226980251](https://github.com/bgross0/exponent-seven/actions/runs/46226980251),
with all 53 named theorem checks across 12 modules passing. Accounting for
five declarations shared by the two isolated projects, the combined result
is **74 distinct new theorem exports plus 24 existing seed theorems**, or
**98 unique audited declarations**. This continuation adds 17 theorem exports
to the earlier accepted CM existence result and closes its point-map comparison.

The [verification bundle](verification/) preserves the earlier accepted
receipts and the new [complete point-map receipt](verification/pointmap/receipt.json),
full module build and signature/axiom logs, artifact digests, and source hash
bindings. The accepted source hashes match the published proof files. The CM
continuation leaves the accepted pure sources unchanged.

The checker compiles the explicit named modules, prints every listed theorem's
type, audits its transitive axiom dependencies, and records source and compiled
object hashes. The permitted axioms are `propext`, `Classical.choice`, and
`Quot.sound`. No independent `leanchecker` replay of the full dependency tree is
claimed. Receipts apply to their exact recorded source bytes and compiler pins.

## Pure batch

| Module | Public theorem checks | Purpose |
| --- | ---: | --- |
| [ShortTwoIsogeny](pure/ShortTwoIsogeny.lean) | 5 | Translation and rational-map formulas for a short Weierstrass two-isogeny |
| [TwoIsogenyCertificate](pure/TwoIsogenyCertificate.lean) | 4 | Denominator-cleared equation and both discriminant factorizations |
| [Local29Certificates](pure/Local29Certificates.lean) | 8 | Exact E389-related congruences modulo 29 and 841 |
| [P5UnitFamilyBridge](pure/P5UnitFamilyBridge.lean) | 9 | Finite evaluations and power-series unit consequences of the existing period seed |
| [BSDCMPeriods](pure/BSDCMPeriods.lean) | 24 existing | The immutable E389/E433 seed, rechecked in this toolchain |

For a source equation `y^2 = x^3 + a*x + b` and a root
`e^3 + a*e + b = 0`, put `B = 3*e^2 + a`. Away from `x = e`, the checked map is

\[
X=x+\frac{B}{x-e},\qquad
Y=y\left(1-\frac{B}{(x-e)^2}\right).
\]

Its target coefficients are `a' = -4*a - 15*e^2` and
`b' = -22*e^3 - 8*a*e`. The polynomial identities hold over a commutative ring;
the rational-coordinate identities use a field and retain the nonzero
denominator hypothesis.

The unit bridge has explicit arithmetic inputs. For example, a polynomial
whose constant coefficient is the E389 period seed times a unit evaluates to a
unit whenever the evaluation argument reduces to zero under the specified
local homomorphism. The corresponding power-series statement derives
invertibility from the constant coefficient, then transports it through ring
specializations and proves order zero after coefficient reduction. Constructing
the arithmetic family and establishing its complete augmentation and
normalization remain separate obligations.

The eight congruence certificates use kernel-reduced `decide`; they supply data
for a later Hensel-lifting and arithmetic-normalization comparison.

## CM batch

The twelve CM modules pass 53 public theorem checks. Five are the same
`ShortTwoIsogeny` declarations as in the pure batch and count once in a combined
total. The source-bound receipts distinguish individual accepted modules from
the overall workflow result.

| Module | Public theorem checks | Purpose |
| --- | ---: | --- |
| [ShortTwoIsogeny](cm/Exp7Lean/CM/ShortTwoIsogeny.lean) | 5, shared | Exact rational formulas |
| [Addition](cm/Exp7Lean/CM/Addition.lean) | 5 | Upgrade the existing point equivalence to an additive equivalence |
| [CurveStepAddition71](cm/Exp7Lean/CM/CurveStepAddition71.lean) | 5 | Prove additivity and kernel cardinality for the actual arithmetic curve map |
| [CurveStepOverlattice71](cm/Exp7Lean/CM/CurveStepOverlattice71.lean) | 7 | Derive lattice index two and the actual two-coset Weierstrass formula |
| [IndexTwoInvariants](cm/Exp7Lean/CM/IndexTwoInvariants.lean) | 5 | Derive the target invariants and identify the prescribed short cubic |
| [VeluTwoTarget](cm/Exp7Lean/CM/VeluTwoTarget.lean) | 6 | Identify TauCeti's actual Velu coordinates and quotient target |
| [PeriodTwoIsogeny](cm/Exp7Lean/CM/PeriodTwoIsogeny.lean) | 2 | Transport the genuine kernel and construct the algebraic quotient |
| [CurveStepIsogeny71](cm/Exp7Lean/CM/CurveStepIsogeny71.lean) | 1 | Specialize to the actual norm-two ideal curves |
| [PeriodPointMap](cm/Exp7Lean/CM/PeriodPointMap.lean) | 6 | Identify both actual period coordinates and the two exceptional cosets |
| [VeluPointMap](cm/Exp7Lean/CM/VeluPointMap.lean) | 5 | Evaluate the algebraic map at actual points using point-place reduction |
| [PeriodIsogenyMap](cm/Exp7Lean/CM/PeriodIsogenyMap.lean) | 1 | Prove the algebraic isogeny's point map equals the period quotient |
| [CurveStepPointMap71](cm/Exp7Lean/CM/CurveStepPointMap71.lean) | 5 | Realize the actual curveMap and expose a named algebraic witness |

For an index-two overlattice `M` of `L`, with nonzero kernel representative `u`
and `e = L.weierstrassP u`, the proved invariant identities are

\[
g_2(M)=60e^2-4g_2(L),\qquad
g_3(M)=88e^3-8e\,g_2(L).
\]

The strongest arithmetic theorem is
`Exp7.K71CurveStep.exists_algebraic_isogeny_inducing_curveMap`. Its only inputs
are the conductor `f`, `[NeZero f]`, `Odd f`, and the invertible fractional ideal
`U`. It concludes that there exists an algebraic isogeny `φ` from the actual
curve for `normTwoUnit f hf * U` to the actual curve for `U`, with both
`φ.degree = 2` and `φ.toPointHom = curveMapHom f hf U`.

The named witness `Exp7.K71CurveStep.normTwoIsogeny` retains this data for later
proofs. Its degree, its pointwise equality with the original `curveMap`, and
its identity-on-complex-representatives formula are all exported theorems.

### Point-map identification

The regular-point argument proves the x- and y-coordinate formulas on the
analytic side. On the algebraic side it proves that the differences from the
expected rational-coordinate values vanish at the source point's place, then
uses TauCeti's actual morphism-reduction theorem. The source point at infinity
and the nonzero kernel point are handled separately. Equality therefore holds
on every complex point, including all exceptional representatives.

The final construction retains a concrete Velu witness, transports it through
the proved target-curve equality, and verifies that this transport preserves
both its degree and its induced point map. No map-evaluation or target-curve
identity is assumed as an additional hypothesis of the final arithmetic theorem.

### Remaining arithmetic scope

This is an algebraic isogeny between the prescribed **complex** period curves.
It does not establish descent to a specified number field or a full arithmetic
normalization theorem. The separate power-series results continue to require
their stated augmentation and local arithmetic inputs. No full BSD result or
new LeftToSolve catalogue closure is claimed.

## Pins and reproduction

| Component | Immutable pin |
| --- | --- |
| Existing CM source | `59323c28b1c1a2f04654dcc8bd2c349154914a72` |
| Existing period seed | `42521920ce4b38bddf458128b61d389f27b14313` |
| TauCeti | `9c71c7c294aaa1e38f3bc7488efb6a291e62d0cd` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Lean | `4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321` |

For the pure project, with the specified Lean toolchain installed:

```sh
cd research/cherry-pick-checks/pure
lake exe cache get
python3 -I ../verify_modules.py --project . --targets targets.json --out results
```

The CM workflow copies the exact existing CM source into a temporary workbench,
overlays only these eight modules, and uses the pinned dependency manifest.
The two workflow files are the complete CI reproduction recipes. They build
only the explicit module import closures; neither requests `Exp7Full`.

## Relation to LeftToSolve

No new catalogue problem is claimed or submitted by this branch. The target
screen discarded already merged proofs and results already formally proved
elsewhere. In particular, the Erdős 292 main density statement is excluded from
the site's eligible catalogue because Formal Conjectures already links a Lean
proof; a missing `proofs/Erdos292.erdos_292.lean` file was insufficient evidence
that it remained open. The contributions here are explicitly scoped additions
to this project's verified proof infrastructure.
