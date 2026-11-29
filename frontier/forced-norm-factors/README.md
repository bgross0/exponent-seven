# Shifted and binary norm tests for exponent-seven conductors

For a prime conductor $q$ with class-group exponent seven, let $m=(q+s^2)/4$, where $s>0$, $s^2\le q$, and $m$ is an integer. If $p>8$ is prime and $p^4\mid m$, then **$m=p^7$**. The theorem `eq_seventh_of_fourth_dvd` uses the project's primitive class-group norm equation. Its hypotheses contain no GRH or zero-free assumption. [Lean source](../../Exp7Lean/Exp7Lean/Arithmetic/ForcedNormFactors.lean)

## Contiguous extension of the published census

The [GRH-free census extension](census/README.md) joins the EKN computation and excludes exponent seven through 3.15 × 10²⁰. It gives the sharp least-split-prime bound 241 on the added search interval, two exhaustive native passes, and an independently kernel-checked subinterval.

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

## First-row coverage

Let $3.9\times10^{30}\le q\le10^{32}$. For every positive odd $s\le10^7$, **one prime fourth-power divisor** of $(q+s^2)/4$ excludes exponent seven. This includes the previously allowed equality $(q+s^2)/4=p^7$. Any prime conductor satisfying that equality in this range has an odd split prime at most 139. [Theorem statements and proofs](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/Coverage.lean)

To check the equality, write $s=2k+1$. The size bounds give $19238\le p<30579$ and $0\le k<5000000$. For each odd sieve prime $\ell$, inertness requires $(2k+1)^2-4p^7$ to be a quadratic nonresidue modulo $\ell$. Zero is impossible at a prime conductor $q>\ell$. The checker intersects the periodic sets of allowed $k$. No shift remains for any base across **1,119 prime bases and 5,595,000,000 pairs**. The count includes pairs whose associated integer lies outside the first row or is composite. [Sieve proof](../../Exp7Lean/Exp7Lean/Arithmetic/ShiftSieve.lean) and [kernel computations](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/ShiftBlocks.lean)

For the first two possible split primes above the floor, 19249 and 19259, a second computation covers the **entire** equation $4p^7=x^2+qy^2$ for $q\ge3.9\times10^{30}$, $q$ prime, $q\equiv3\bmod8$ and $y\ge1$. Necessarily $y=1$. The possible $x$ run through 129119945609917 and 175890196726654 respectively, starting at zero. Every such prime conductor has a split prime at most 251. Consequently, a conductor with class-group exponent seven and $q\ge3.9\times10^{30}$ has **no split prime below 19267**. At the lower endpoint the single-prime norm inequality reached 19237. [First certificate](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/P19249.lean) and [second certificate](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/P19259.lean)

There are 370,677,984 unit residue classes modulo $19249\cdot19259$. For each prime, the nonzero squares occur in pairs of roots $x,-x$. The Chinese remainder theorem therefore gives exactly 92,669,496 classes in which both primes are inert. The two tests exclude the other 278,008,488 classes. These are counts over a full period. The number of prime conductors in the interval passing the earlier tests is a separate question. Above $4\cdot19259^7$ the single-prime norm bound already enforces both signs.

For a quadratic order with negative fundamental discriminant in the first interval, either a split prime below 19267 or a fourth-power hit at an odd shift through ten million proves that the exponent of its class group differs from seven. [Fundamental-discriminant theorem](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/Fundamental.lean)

Coverage of the whole first row still needs an argument for conductors whose least split prime is at least 19267 and whose five million short shifted norms are all fourth-power-free. The longer shift window in the preceding section retains its at-most-one conclusion.

From the repository root, the independent integer replay runs with `python3 frontier/forced-norm-factors/replay_shifted_powers.py`. In `Exp7Lean/`, build `Exp7Lean.Arithmetic.FirstRow.Fundamental` with Lake and run `lake env lean ../frontier/forced-norm-factors/FirstRowAudit.lean` to recover the statements and axioms. The receipt includes the separate kernel replays and the generator commands for both prime certificates. [Verification receipt](first-row-verification.log)

## Unconditional conductor windows

Let $L=39\cdot10^{29}$, $H=10^{32}$ and $W=2^{34}=17{,}179{,}869{,}184$. For every negative fundamental discriminant $D$ with $L\le |D|\le L+W$ or $H-W\le |D|\le H$, the class group exponent differs from seven. The endpoints are inclusive. Discriminant size is the only interval-specific input. [Class-group theorem and split witnesses](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/Windows.lean)

| Conductor interval | Primes in certificate | Prime range | Indices $q\equiv3\pmod8$ |
|---|---:|---:|---:|
| $[L,L+W]$ | 31 | 19,267–19,531 | 2,147,483,648 |
| $[H-W,H]$ | 34 | 30,593–30,937 | 2,147,483,648 |

The norm and splitting checks use the same list of primes. For each prime $p$ on the list, the equation $4p^7=x^2+qy^2$ has no positive-$y$ solution anywhere in its window. In these two lists the norm bound forces $y=1$. The interval of possible values of $4p^7-q$ lies strictly between consecutive squares. Even the smallest prime in each list has $4p^7$ above the upper endpoint, so the conductor bound $q\le4p^7$ alone permits the whole window. [General norm-gap proof](../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow.lean)

For every *prime* $q\equiv3\pmod8$ in the window, at least one listed $p$ splits. Lean marks explicit square roots of $-q$ modulo $p$ and intersects the surviving residue masks over 512 consecutive blocks. Each intersection is zero. Primality and $q>p$ exclude ramification. The project's unconditional norm equation for a split prime now rules out exponent seven. No small-split or cube witness is required as a hypothesis. [Lower certificate](../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow/Lower.lean) · [Upper certificate](../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow/Upper.lean)

The remaining interior is $L+W<|D|<H-W$. Both windows together cover 34,359,738,370 integer sizes. This finite computation gives no estimate for the number of exponent-seven fields in the interior. [Reproduction and resource limits](windows/README.md) · [Verification receipt](windows/verification.log)

## Binary cube certificates

For a candidate conductor $q$, suppose $s^2+qv^2=4p^3u$ with $u>0$, $p$ an odd prime different from $q$, and $p\nmid v$. If the class group has exponent seven, then there must be integers $X,Y$ satisfying

$$
X^2+qY^2=4pu^2,\qquad Y\ne0.
$$

The theorem applies at any size of the input coordinates. Consequently $q\le4pu^2$, and if $4pu^2<4q$ the integer $4pu^2-q$ must be a square. For any $u$, the Lean function `possibleNorm` tests each positive $Y\le\lfloor\sqrt{4pu^2/q}\rfloor$. Its equivalence with existence of an integral solution is proved in both directions. A false result yields an exclusion for the class group of a quadratic order of negative fundamental discriminant. [Norm theorem and finite test](../../Exp7Lean/Exp7Lean/Arithmetic/CubicNorm.lean) · [Class-group theorem](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/Cubic.lean)

To derive the second equation, take the primitive witness $x^2+qy^2=4p^7$ for the split prime $p$. Set $a=s^2-2p^3u$ and $b=sv$, so $a^2+qb^2=4p^6u^2$. The product of $ay-bx$ and $ay+bx$ is divisible by $p^6$. Their difference is $2bx$, which is coprime to $p$. Choose the sign of $b$ so that $p^6\mid ay+bx$. The same power divides $ax-qby$ by the quadratic product identity and $p\nmid b$. Parity gives a further factor two in each coordinate. Dividing the product coordinates by $2p^6$ gives the claimed norm. If $Y=0$, the resulting equation would make $p$ a rational square.

For an ordinary positive odd shift ($v=1$, $s^2\le q$), a cube divisor of $(q+s^2)/4$ forces $4qp^5\le(q+s^2)^2$. Throughout $39\cdot10^{29}\le q\le10^{32}$, a cube with **$p\ge1{,}903{,}654$** at any odd $s\le10^7$ therefore excludes exponent seven. This includes exact multiplicity three.

### A conductor with five million fourth-power-free shifted norms

Take $q=9646335860225806973905426398787$. The following two split primes each provide a binary certificate. The lattice search reconstructs the displayed inputs from $q,p$ alone. The last two columns count the possible positive second coordinates before testing any residual squares.

| $p$ | $s$ | $v$ | $u$ | Original $4p^7$ | Translated $4pu^2$ |
|---:|---:|---:|---:|---:|---:|
| 2,500,009 | 1 | 3 | 1,389,057,361,999 | 15,909,052 | 1 |
| 1,000,003 | 37,581,892,212,644,079 | 17 | 1,050,037,971,101,923 | 643,951 | 676 |

At the first prime $q\le4pu^2<4q$. The residual $9648537150303179569208037537249$ lies strictly between the squares of $3106209450488356$ and $3106209450488357$. Lean proves that both $p$ and the cofactor are prime, that no positive shift $s\le10^7$ satisfies $p^3\mid q+s^2$ for this $p$, and that the residual excludes exponent seven. At the second prime the Lean kernel checks all 676 residuals. [Example and certificates](../../Exp7Lean/Exp7Lean/Arithmetic/CubicNormExample.lean)

Separately, a Python integer replay tested all 2,399,781 primes through 39,407,201, the exact fourth-root bound for this conductor. For each odd split prime it lifted the two possible roots to the prime square and checked fourth-power divisibility at the positive odd shifts in those residue classes. All five million ordinary shifted norms are fourth-power-free. The example also has 71 split, so the existing small-split test independently excludes it. Coverage for *every* conductor surviving the small-split tests remains open. [Fourth-power replay](replay_cube_example.py) · [Build, kernel and arithmetic receipts](cubic-verification.log)

From the repository root, run the following to reproduce the witness search and integer comparison. The scripts use Python 3 and SymPy. The search reduces the integer lattice $s\equiv rv\pmod{2p^3}$ with respect to $s^2+qv^2$, where $r$ is an odd root of $-q$ modulo $p^3$. Either reduced basis vector with $p\nmid v$ supplies a witness. The theorem accepts the resulting integers directly.

```sh
python3 frontier/forced-norm-factors/find_cube_witness.py 9646335860225806973905426398787 2500009
python3 frontier/forced-norm-factors/find_cube_witness.py 9646335860225806973905426398787 1000003
python3 frontier/forced-norm-factors/replay_cube_example.py
cd Exp7Lean
lake build Exp7Lean.Arithmetic.CubicNormExample Exp7Lean.Arithmetic.FirstRow.Cubic
lake env lean ../frontier/forced-norm-factors/CubicAudit.lean
```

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

## How many primes can split together?

Let $B$ be the 426 primes from 19,267 through 23,447 inclusive. If $q\ge39\cdot10^{29}$ is a prime conductor with class group exponent seven, at most **ten** primes in $B$ split. All primes in $B$ are unramified. Consequently at least 416 are inert, and the signed sum satisfies

$$
\sum_{p\in B}\left(\frac{-q}{p}\right)\le -406.
$$

The same bound applies at every point in the first row and continues above its upper endpoint. Eleven split primes in this band exclude exponent seven, even when all smaller primes tested are inert. To exclude the remaining conductors by this criterion, one still needs to show that each has eleven such primes or has another exclusion witness. [Split count, character sum and fundamental-discriminant theorem](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/SplitMass.lean)

For every $p\in B$, $p^7<39\cdot10^{29}\le q$. Splitting therefore forces a first-slice equation $q+x_p^2=4p^7$. The coordinate $x_p$ may differ for each $p$, but all the equations have the same $q$. At an auxiliary prime $\ell$, the arithmetic norm bound forces inertness, which restricts $q\bmod\ell$. For each allowed residue we retain exactly the prime bases for which $4p^7-q$ is a square modulo $\ell$, including zero. Intersections over twelve auxiliary primes bound every possible set of simultaneous splits. The proof uses no GRH input. [Counting proof](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/SplitBudgetData.lean)

The independent Python replay enumerates conductor residues using Euler’s criterion and counts ordinary bitsets. Lean indexes the progression $q=3+8k$ and counts packed base-512 digits modulo 511. The band has only 426 entries, so a count cannot wrap. The first four auxiliary primes give 180 cases, each checked separately. [Python replay](replay_split_budget.py) · [Verification receipt](split-budget-verification.log)

For $q>4\cdot23447^7$, the elementary norm-size bound already makes the entire fixed band inert. A separate moving-band theorem handles this change of scale. At **every** exponent-seven conductor in the closed first row, there must be at least **68 distinct inert primes** with

$$
p^7<q<4p^7.
$$

Each of these primes passes the elementary size test. If any such $p\equiv1\pmod3$ splits, the first norm equation gives $q+x^2=4p^7$. Since the prime conductor exceeds three, reduction modulo three forces $q\equiv1\pmod3$ and $3\mid x$. Every unit modulo nine satisfies $p^6\equiv1\pmod9$, so the equation gives $q\equiv4p\pmod9$. Prime bases in the other residue classes are inert. Five overlapping-endpoint intervals $[F,2F]$, starting at $F=39\cdot10^{29}$ and doubling, supply 68 verified prime witnesses for every possible conductor residue. [Moving-band theorem](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/SplitMass.lean) · [Prime witnesses](../../Exp7Lean/Exp7Lean/Arithmetic/FirstRow/SplitResidueSamples.lean)

With the pinned Lean toolchain available, the following commands reproduce the split-count and moving-band checks on the Precision. The normal imports and compiled dependencies from the native workspace are required.

```sh
cd Exp7Lean
run=../frontier/forced-norm-factors/windows/precision-run
"$run" lake build Exp7Lean.Arithmetic.FirstRow.SplitMass
for module in SplitBudgetData SplitBudgetTables SplitBudgetCheck SplitResidueSamples SplitMass; do
  "$run" lake env leanchecker -v "Exp7Lean.Arithmetic.FirstRow.$module" || exit
done
"$run" lake env lean -j1 ../frontier/forced-norm-factors/SplitBudgetAudit.lean
"$run" python3 ../frontier/forced-norm-factors/replay_split_budget.py
```

## Pairs of split primes

For each conductor in the first row, at most one prime in a specified 400-integer band can split if its class group has exponent seven. Two split primes in the first slice must also differ by more than ten. A divisor search supplies these obstructions and excludes five explicit progressions in the interior. [Proof, ranges and reproduction](prime-pairs/README.md)
