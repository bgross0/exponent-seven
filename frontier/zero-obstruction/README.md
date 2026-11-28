# Zero obstruction with the certified smoothed Haar cubic

For any negative fundamental discriminant `D` with
`39 × 10^29 ≤ |D| ≤ 10^162`, Lean proves that class group exponent seven
forces `D = -q` for a prime `q ≡ 3 (mod 4)` and forces a zero of the actual
quadratic Dirichlet L-function of that conductor with **`0.51 < Re ρ < 1`
and `|Im ρ| ≤ 60`**. The proof uses neither GRH nor an external zero table.
The prime-conductor theorem is `exp7_forces_height60_zero` and the
discriminant theorem is `fundamental_exp7_forces_height60_zero`.
Both are in [Height60.lean](../../Exp7Lean/Exp7Lean/Frontier/Height60.lean).

This work continues the height-60 argument in commit
`462b231fb1fdd3133de798e2d89501434a86e1a3` on `grh-import-audit`, beyond the
original `frontier-zero-obstruction` branch. The [historical source tree](https://github.com/bgross0/exponent-seven/tree/462b231fb1fdd3133de798e2d89501434a86e1a3/frontier)
retains the original interval implementation and auxiliary audit scripts.
The historical analytic audit and
integer verifier are restored unchanged in `../zero-audit/` and
`../zero-integer/`. Their original review and execution statements describe
that earlier work. The new replay is recorded separately here.

## What is proved

Statements about zeros and class groups use the existing quadratic character
`chi q`, completed L-function multiplicity `EF.mult`, and arithmetic predicate
`IsExp7`. The number-theoretic analytic statements concern prime `q` with `q % 4 = 3`. They do not replace
zeros by an arbitrary finite list or introduce a new L-function model.

| Module in `Exp7Lean/Exp7Lean/Frontier/` | Proved result |
| --- | --- |
| `Pointwise.lean` | The pointwise explicit-formula identity with each zero's real part retained, and absolute summability of its kernel. Under a separate GRH hypothesis it recovers the old kernel. |
| `DampedFormula.lean` | For every existing `WeilAdmissible` test function and real damping `delta > 1/2`, the unconditional integrated identity. The exchange of the zero sum and integral is justified by a uniform Poisson bound and the existing weighted zero density. |
| `ZeroMass.lean` | Exact real-axis partial fractions; the standard zero mass is at most twice the completed logarithmic derivative at 2; the shifted mass at `T > 0` is at most the completed logarithmic derivative at `T+1`, divided by T. |
| `ZeroLoss.lean` | The quartic high-zero tail comparison, summability and total high loss; the combined lower bound for the zero sum given explicit low/high test-function estimates. No high-zero critical-line assumption is needed. |
| `Obstruction.lean` | Multiplicity-preserving reflection; a negative certificate margin forces an actual L-function zero with `Re rho > 1/2+d` and `abs (Im rho) <= T`. The final wrapper connects the existing exponent-seven norm cutoff to the inert prime sum. |
| `ComplexTransform.lean` | Exponential twisting and convolution factorization for complex frequencies; direct box integration proves the transform of the actual smoothed Haar function. |
| `SmoothedKernel.lean` | Entire extensions of G and H via complex sinc; the removable value at zero; the closed transform formula and nonnegativity on the real axis. |
| `SmoothedCorrelation.lean` | H is the complex Fourier transform of the actual correlation divided by the explicit constant `2a-2b`, at every complex frequency. Its identification with the squared L2 norm is proved in `SmoothedNorm`. |
| `SmoothedDecay.lean` | The exact quartic strip bound and high-zero loss for H, with the same constant as the height-60 audit. No high-zero strip hypothesis or GRH is required. |
| `SmoothedSum.lean` | Absolute convergence of the concrete complex zero sum; its real-part lower bound; the concrete-kernel obstruction wrapper with convergence and high-zero decay discharged. |
| `SmoothedShape.lean` | Interval overlap identifies the actual convolution with a real continuous function; oddness, compact support and the central ramp, plateau and outer ramp are proved. |
| `SmoothedNorm.lean` | Integrating the three squared pieces proves `integral norm(g)^2 = 2a-2b` when `0 < b` and `2b <= a`. The actual correlation is real and has value one at zero. |
| `SmoothedSupport.lean` | The correlation is continuous, integrable, even, and vanishes whenever `abs u >= 2(a+b)`. |
| `SmoothedAdmissible.lean` | Fourier and cosine inversion; spectral integral `2*pi`; `abs f <= 1`; `WeilAdmissible` for the concrete kernel and the exact row parameters. The unconditional damped formula is instantiated for every natural `X > 1`. |
| `SmoothedCubic.lean` | The actual correlation equals the exact truncated cube sum for every real argument and natural `X > 1`. All seven closed polynomial cells agree with it, including both evaluations at every shared endpoint. |
| `SmoothedArch.lean` | Absolute integrability and the exact row bound `J ≤ 14/(3N)`. The height-60 theorem uses this bound, the verifier’s low-loss coefficient and the proven high-zero estimate. |
| `SmoothedLow.lean` | The exact low-zero bound for every row cutoff through one million. Each of the four listed rows discharges both transform estimates and the inert cutoff in the height-60 theorem. |
| `CosineLaplace.lean` | The compact cosine–Laplace transform is entire in the damping parameter. Two spatial integrations by parts give uniform inverse-square decay on bounded parameter sets. The row cubic is twice continuously differentiable at every knot. |
| `PoissonLaplace.lean` | In the positive-width region the Poisson pairing equals the compact spatial integral, including its exact normalization. |
| `Undamped.lean` | The zero series is entire in the damping parameter. Multiplicity-preserving reflection gives the actual undamped row formula. The resulting identity supplies the analytic side of each row inequality. |
| `ConductorMass.lean` | Conductor-only upper bounds at 2 and 61 using the actual logarithmic derivative and digamma values. A single strict inequality for the inert sum suffices on each conductor interval. |
| `RowBudgets.lean` | Four kernel-checked sufficient thresholds for those inequalities. |
| `FinitePrimeSum.lean`, `PrimeTotals/` | The certified integer evaluator bounds the real von Mangoldt sum. The eleven certificate modules check every prime base and supported power through the four cutoffs. |
| `Height60.lean` | The uniform obstruction for prime conductors and fundamental discriminants, with all row estimates supplied. |
| `Rows.lean` | The four exact integer intervals cover `[39*10^29, 10^162]`, each cutoff satisfies `4*X^7 < Qmin`, and every hypothetical exponent-seven field in the range supplies an inert row. |

There are 166 named theorems, plus three exact numerical regression examples.
`Checks.lean` prints all 166 theorem axiom dependencies. The only permitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`. Hypotheses of the
conditional assembly theorem are still hypotheses even though they do not
appear in the axiom list.

The unconditional kernel uses

```text
(1/2 + delta - Re rho) /
  ((1/2 + delta - Re rho)^2 + (t - Im rho)^2).
```

Its width is positive when `delta > 1/2`. The previous pipeline's width was
`delta`, obtained only after imposing GRH. This difference is why the old
continuation proof cannot simply be reused to assert the undamped formula.

## Concrete kernel and proof boundary

For `0 < b < a`, the formal definitions use the actual convolution
`g = (1_[-a,0) - 1_[0,a)) * (1_[-b,b)/(2b))` and its reflected correlation
`f(u) = (g * g(-.))(u)/(2a-2b)`. The complex transform is proved to be

```text
G(z) = -i*a^2*z*sinc(a*z/2)^2*sinc(b*z),
H(z) = a^4*z^2*sinc(a*z/2)^4*sinc(b*z)^2/(2a-2b).
```

Complex sinc is defined by the analytic divided difference of sine, so these
formulas include zero without a division-by-zero convention. For nonzero z,
Lean proves the equivalent closed formulas in the historical audit.

For `σ ≥ 2`, the absolutely convergent Dirichlet series gives
`|Re (L′/L)(σ)| ≤ 1/2 + 3 log(2)/4` by summing `log(n)/n²`.
Evaluating the gamma factor gives `2 M(2) ≤ log(q) + 1` and
`M(61)/60 ≤ (log(q) − log(π) + H₃₀ − γ + 4)/120`, where
`M(σ) = logDerivativeMass q σ`. Substitution at the upper endpoint of
each row gives the strict thresholds below.

| Prime cutoff X | Upper conductor endpoint | Sufficient threshold | Integer lower endpoint for the inert sum, rounded down to six decimals |
| ---: | ---: | ---: | ---: |
| 19,000 | 10³² | 76 | 76.650521 |
| 30,000 | 10⁴⁰ | 95.25 | 95.424837 |
| 100,000 | 10⁶⁰ | 150 | 168.193072 |
| 1,000,000 | 10¹⁶² | 420 | 484.511342 |

At scale `10²⁰`, each block checks the integer lower endpoint of the signed
sum over its prime powers. Twice the block total divided by the scale gives
the lower endpoint displayed above. The verifier checks primality for every
base below the cutoff. For bases above 1000 it uses the fact that every
composite up to one million has a divisor in `1000!`. The Lean proof of
`inertSum_four_rows` uses the exact integers before decimal rounding.

For `x >= 0`, the spatial function is `-x/b` on `[0,b]`, `-1` on
`[b,a-b]`, `(x-a-b)/(2b)` on `[a-b,a+b]`, and zero beyond. Its squared
integrals on the three pieces are respectively `b/3`, `a-2b`, and `2b/3`.
Oddness doubles their sum to `2a-2b`; this establishes `f(0)=1` for the
actual convolution. Fourier inversion then proves the existing
`WeilAdmissible` interface.

For the undamped proof, put `L = log X` and write a zero as `ρ = β + iγ`.
The spatial transform is

```text
Q(w,γ) = 2 ∫₀ᴸ f(u) exp(-wu) cos(γu) du.
```

For real `δ > 1/2` the term `Q(δ + 1/2 - β, γ)` equals the existing
Poisson pairing by Fourier inversion and Fubini. On each bounded set of
complex damping parameters, two integrations by parts bound the term by
`K/(1+γ²)`. The weighted zero-density theorem then gives locally uniform
convergence of the series with multiplicities. The identity theorem extends
agreement with the arithmetic side to `Re δ > 0`, and right continuity
gives its value at zero. Pairing `ρ` with `1 - conj ρ` combines the two
opposite horizontal shifts into `Re H((ρ-1/2)/i)`. This gives
`smoothed_row_undamped_formula` for every `X > 1`.

`smoothCorrelation_row_eq_truncatedCubic` expresses the autocorrelation as a
sum of translated positive-part cubes at `t = u/log X`. The proof integrates
pairs of overlapping linear ramps exactly. `smoothCorrelation_row_eq_piece`
covers every polynomial selected by a closed cell of the evaluator. Verification
reads the rational shifts, divisor and Horner coefficients from the integer
program and checks both symbolic identities in Lean for arbitrary real `t`.

For the row parameters, write `N = 2a-2b = 49 log(X)/50`. On each closed
cell, the polynomial `f(u)-1+3u/N` has nonnegative Bernstein coefficients.
Beyond the support, the same inequality follows from `f(u)=0`. For positive
`u`, the elementary inequality `1+2u ≤ exp(2u)` gives
`u aKer(u) ≤ (1+2u) exp(-3u/2)`. The latter function integrates to
`14/9` on the positive half-line. Combining the two bounds proves absolute
integrability and `Jterm f ≤ 14/(3N)`, the budget used by the integer verifier.

For a complex frequency `z = t + iη`, oddness expresses the real part of
`G(z)` as twice a cosine integral on the positive half-line. Its weight
at `e = |η|` is `-g(x) sinh(e x)`. Taking absolute values and evaluating
at `z = i d` gives the first term of `haarLowLoss` after squaring and
dividing by `N`. The weight rises to `sinh(e(a-b))` at `a-b`, then falls
to zero. Applying the second mean value theorem on both intervals cancels
the common endpoint and proves `|t Re G(z)| ≤ 4 sinh(d(a-b))`. These two
bounds give the verifier's exact coefficient even at `t = 0`. Lean checks
the sufficient taper conditions `7b ≤ a` and `d(a+b) ≤ 1` for every
integer cutoff from 2 to one million at `d = 1/100`.

## What remains

The implication gives a finite-height target for any proposed counterexample
in the stated conductor range. To exclude exponent seven there without GRH,
one must still rule out such zeros for the relevant characters or exclude the
fields by a different arithmetic argument. The theorem does not exhibit a
field of exponent seven in this range or an off-line zero.

The normalization of the undamped identity agrees with the normalization in
[Carneiro et al., Lemma 9, equation (3.1)](https://arxiv.org/html/2404.08380v2#S3).
The Lean proof derives the identity from the project’s unconditional pointwise formula.

## Verification

The pinned toolchain is Lean `v4.37.0-rc1`. Run from the repository root:

```sh
python3 frontier/zero-obstruction/verify.py
```

The script builds the focused frontier target, checks the root import,
replays all 38 frontier modules with `leanchecker` against compiled imports, audits
the printed axiom dependencies, runs the seven integer arithmetic tests,
and reproduces all four rows. It records source hashes, commands, results
and logs in `verification/`. This does not rebuild the old class-group search
certificates, reprove the external analytic argument, or check every imported
Mathlib module afresh.

The reproduced height-60 residual lower endpoints are:

| X | Residual lower endpoint |
| ---: | ---: |
| 19,000 | 1.040803 |
| 30,000 | 0.253506 |
| 100,000 | 23.119888 |
| 1,000,000 | 75.929004 |

These residuals come from the independent outward-rounded Python computation.
The Lean proof certifies the sufficient thresholds in the table above.
`integer-replay.json` retains the complete Python run.
