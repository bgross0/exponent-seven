# Fourth-power tests for exponent-seven conductors

For a prime conductor $q$ with class-group exponent seven, let $m=(q+s^2)/4$, where $s>0$, $s^2\le q$, and $m$ is an integer. If $p>8$ is prime and $p^4\mid m$, then **$m=p^7$**. The theorem `eq_seventh_of_fourth_dvd` uses the project's primitive class-group norm equation. Its hypotheses contain no GRH or zero-free assumption. [Lean source](../../Exp7Lean/Exp7Lean/Arithmetic/ForcedNormFactors.lean)

## Why a fourth power suffices

The prime $p$ splits because $-q\equiv s^2\pmod p$ and $p\nmid s$. A primitive witness gives $4p^7=x^2+qy^2$ with $y>0$ and $p\nmid y$. Factoring gives

$$
(x-sy)(x+sy)=4p^7-4my^2.
$$

The two factors cannot both be divisible by $p$, since their difference is $2sy$. One factor must contain $p^4$. But $(x+sy)^2\le 2(x^2+s^2y^2)\le 8p^7<p^8$, so that factor must be zero. The positive sum leaves $x=sy$, hence $my^2=p^7$. Primitivity now forces $y=1$.

## Which conductors the test excludes

- For $q>4\cdot 8^7$, exponent seven implies that at least one of $(q+1)/4$ and $(q+9)/4$ is free of prime fourth-power divisors. These integers differ by two and cannot both be seventh powers of primes.
- For $q\ge 3.9\times10^{30}$, **at most one positive odd shift $s\le 10^{13}$** can give a norm with a prime fourth-power divisor. Such a prime must exceed 19000 by the single-prime norm bound. Consecutive seventh powers above that threshold are farther apart than the full variation of the shifted norms. This is `unique_fourth_power_shift`.
- For $3.9\times10^{30}\le q\le10^{32}$, a single short root suffices at $p=30649$. If $1\le s\le10^{15}$ and $4\cdot30649^4\mid q+s^2$, then `first_row_short_root_30649` proves `¬ IsExp7 q`. More generally, `not_isExp7_of_short_root` takes $q+s^2<4p^7$ and $s^2\le q$ as size bounds.

## Examples with all four pilot primes inert

Each conductor below is prime, lies in the stated interval, is 3 modulo 8, and has 30593, 30631, 30637 and 30643 inert. Lean checks the primality certificates, symbols, divisibilities, and exclusions. [Example proofs](../../Exp7Lean/Exp7Lean/Arithmetic/ForcedNormExamples.lean)

| Conductor $q$ | Shift $s$ and prime $p$ with $p^4\mid(q+s^2)/4$ | Additional check |
|---|---|---|
| 3900074952819176675064797819467 | $s=1,\ p=30649$ | 19 splits |
| 3900261278956217451889819429147 | $s=3,\ p=30649$ | 29 splits |
| 4328097483370027748812525877707 | $s=5,\ p=30649$ and $s=6160204592197,\ p=42299$ | Both original norms are squarefree. 19 splits. |

The third example passes the two original fourth-power tests. Its proof of exclusion applies the two-shift theorem. All three examples have an independent exclusion from a smaller split prime. A GRH-independent classification by these tests still requires a coverage theorem for the remaining candidate conductors. In particular, the existence of two distinct split prime factors for the original pair of norms supplies no fourth-power divisibility by itself.

## Reproduce the checks

From `Exp7Lean/`, using the pinned Lean 4.37.0-rc1 toolchain, run

```sh
lake build Exp7Lean.Arithmetic.ForcedNormFactors Exp7Lean.Arithmetic.ForcedNormExamples
lake env leanchecker -v Exp7Lean.Arithmetic.ForcedNormFactors
lake env leanchecker -v Exp7Lean.Arithmetic.ForcedNormExamples
lake env lean ../frontier/forced-norm-factors/Audit.lean
```

The receipt records the proof source commit, toolchain, Mathlib revision, command exits, statements and axiom lists. [Local verification receipt](verification.log)
