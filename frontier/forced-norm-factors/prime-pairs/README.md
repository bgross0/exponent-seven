# Two split primes in the first conductor row

Let $q$ denote the absolute discriminant and let $L=39\cdot10^{29}$. On the closed interval from $L$ to $10^{32}$, the exponent-seven norm equation imposes the following restrictions without GRH.

* If primes $p<r$ both split and $r^7<q$, then $r-p>10$.
* At most one prime in the band selected below can split. Every prime in its band satisfies $p^7<q<4p^7$, so the elementary norm-size bound alone permits each one. At a shared conductor endpoint use the earlier row.

| Conductor range | Inclusive prime band | Number of primes |
| --- | --- | ---: |
| $L$ through $2L$ | 23001–23400 | 43 |
| $2L$ through $4L$ | 25401–25800 | 40 |
| $4L$ through $8L$ | 28101–28500 | 34 |
| $8L$ through $16L$ | 31101–31500 | 39 |
| $16L$ through $10^{32}$ | 34401–34800 | 40 |

For a negative fundamental quadratic discriminant in this range, a qualifying pair of split primes suffices to exclude class-group exponent seven. A remaining conductor could have zero or one split prime in its band. A proof covering every such conductor remains open. [Lean statements](../../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/PrimePairExclusion.lean)

## Why a finite divisor search suffices

The primitive norm theorem gives $q+x^2=4p^7$ and $q+u^2=4r^7$ in the first slice. Subtraction gives
$$
 (u-x)(u+x)=4(r^7-p^7).
$$
A positive divisor and its complementary factor determine $x$ and hence determine $q$. Lean checks a full factorization of each difference, proves its factors prime by Lucas certificates, and checks the full divisor list. Each candidate violates the size, parity, or small-prime restrictions. Completeness of the selected pairs is also checked. Any prime in the search interval is coprime to $200!$, and the verifier covers every integer base from 19200 through 37299.

The eight primality batches and eleven pair-search batches have separate Lake targets so a completed range can be reused.

The independent Python replay uses the half-factors of $r^7-p^7$. Here $x,u$ are odd, so halves of their sum and difference are integers. It uses Euler's criterion at the auxiliary primes. Across the 5,025 distinct pairs there are 251,320 unordered positive factor pairs, 11,053 candidate occurrences in the required range, and 8,456 occurrences after the mod-eight filter. Every remaining occurrence meets an obstruction at an auxiliary prime at most 53. Counts can include repeated integers and composite sizes. [Kernel verifier](../../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/PrimePairs/Kernel.lean) and [independent replay](generate.py)

## Explicit sizes and fundamental discriminants

The five disjoint progressions contain 3,432,245,699 distinct integer sizes. Their terms are congruent to 163 modulo $8\prod_{3\le\ell\le37,\ \ell\text{ prime}}\ell$. This ensures the required mod-eight residue and inertness at all odd primes through 37. Each term plus one is divisible by the smallest and largest primes in its band, so both primes split. The count includes composite sizes. The overlap with earlier exclusion criteria has not been measured. The last column gives an actual prime size with inertness at every odd prime through 97. For each of these five primes, its negative is a fundamental discriminant. [Progression proof](../../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/PrimePairProgressions.lean) and [five prime certificates](../../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/PrimePairExamples.lean)

| Split primes | Progression length | Example prime conductor |
| --- | ---: | ---: |
| 23003, 23399 | 244,104,470 | 3906064438687645378119305890723 |
| 25409, 25799 | 400,864,004 | 7801038961150073902263940900123 |
| 28109, 28499 | 656,058,375 | 15600603705032481031103677109803 |
| 31121, 31489 | 1,072,593,310 | 31203971182503693568090703607163 |
| 34403, 34781 | 1,058,625,540 | 62403119806543531851249200787163 |

## Reproduction

Use the pinned native Lean 4.37.0-rc1 workspace. From its `Exp7Lean` directory run the following in Bash. The Python command requires GNU `factor` and verifies the generated Lean table byte for byte.

```sh
run=../frontier/forced-norm-factors/windows/precision-run
"$run" lake build Exp7Lean.Arithmetic.FirstRow.PrimePairExamples
for src in Exp7Lean/Arithmetic/FirstRow/PrimePairs/{Kernel,Encoding,Tables}.lean \
           Exp7Lean/Arithmetic/FirstRow/PrimePairs/Checks/*.lean \
           Exp7Lean/Arithmetic/FirstRow/PrimePairs/Check.lean \
           Exp7Lean/Arithmetic/FirstRow/PrimePair{Exclusion,Progressions,Examples}.lean; do
  target=${src%.lean}
  "$run" lake env leanchecker -v "${target//\//.}" || exit
done
"$run" lake env lean ../frontier/forced-norm-factors/prime-pairs/Audit.lean
"$run" python3 ../frontier/forced-norm-factors/prime-pairs/generate.py
```

On the Precision, all 26 modules passed individual kernel replay and all 17 named declarations reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The final timed commands took 653.21 seconds in total and peaked at 1,062,785,024 bytes with zero cgroup swap. Those timings use the existing dependency cache. [Verification receipt and printed theorems](verification.log)

The [overlap audit](overlap/README.md) checks how many of these progression terms also satisfy the earlier single-prime exclusion. The [original four-prime pilot](original-pilot/README.md) retains its separate Lean sources and original kernel receipts.
