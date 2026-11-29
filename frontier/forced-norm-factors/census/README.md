# A GRH-free extension of the exponent-seven census

Consider a negative fundamental discriminant `D`. Combined with the enumeration by Elsenhans, Klüners and Nicolae (EKN), the computation here gives **exactly 33 fields of class group exponent seven through |D| = 3.15 × 10²⁰**. The larger interval uses an exhaustive native computation. A subinterval just beyond EKN's grid has a separate proof entirely in the Lean kernel.

EKN give the 33 fields through 3.1 × 10²⁰ in Theorem 1 and Table 1. Remark 1 after Algorithm 5 reports the search for fields without a split prime through 193 up to 3.14 × 10²⁰. For a putative exponent-seven field above 3.1 × 10²⁰, the least split prime `p` must satisfy `4p⁷ ≥ |D|`, hence `p > 193` and `4p⁸ > |D|`. The remark therefore covers the stretch between those two published bounds. The 64 periods explicitly specified in Algorithm 5 end just before `B = 314823568685307601920`. Our full interval starts below the remark's bound and ends **188635163386870200** integer sizes past that grid boundary. [Paper, Theorem 1 and Algorithm 5](https://arxiv.org/pdf/1803.02056) · [Authors' source and results](https://math.uni-paderborn.de/en/ag/ca/research/exponent/exponent0)

## What the computation proves

The exact interval of discriminant magnitudes is
```text
313999658971675917240 ≤ |D| < 315012203848694472120
```

Genus theory reduces an exponent-seven field in this range to `D = −q` with `q` prime. The norm bound excludes a split 2, forcing `q ≡ 3 mod 8`. For every prime in this progression in the interval there is a split prime **at most 241**. Since `4·241⁷` is below the lower endpoint, the necessary norm inequality rules out exponent seven throughout. The value 241 is attained at the prime **314085381851590228147**. At that conductor every smaller prime fails the splitting test. [Norm bound and mod-eight reduction](../../../Exp7Lean/Exp7Lean/Arithmetic/NormBounds.lean) · [Fundamental discriminant reduction](../../../Exp7Lean/Exp7Lean/Fundamental.lean)

Let `W = 8·3·5·…·41 = 1217001054108840`, where the product is over odd primes. The endpoints are `258011W` and `258843W`. A prime conductor without a split prime through 193 has Legendre symbol `(−q/p) = −1` at each odd prime through 193. A zero symbol makes the integer divisible by `p < q`. There are exactly 10,777,536,000 eligible residues modulo W, the product of `(p−1)/2` over its odd prime factors. Each represents 832 positions. The two complete passes report identical pairs of conductor and first non-inert prime for all **3,110** integers surviving through 193.

- The [forward program](continuous.cpp) forms two coprime groups of residues. Their CRT sums run once through the admissible residues modulo W. It sieves all 832 translates with tables of explicit squares and bitwise intersections.
- The [reverse program](replay.cpp) counts down from the upper endpoint, starting with the complementary mod-eight class. It lifts all admissible mixed-radix digits and uses Euler's criterion. It traverses the remaining primes in descending order, accumulating rejections. It shares no sieve tables or enumeration code with the forward program.
- The [ledger verifier](verify.py) checks complete shard indices, sizes and totals, rejects duplicates, compares the exact survivor sets, and recomputes each survivor's symbols starting at 3. The two integers with first non-inert primes above 241 have proper factors. The remaining entries carry a modular square root. For a prime conductor each such root demonstrates splitting because its prime is smaller than the conductor.

## Verification boundary

| Result | Evidence |
| --- | --- |
| Every eligible prime has a split prime ≤127 in the **closed** interval [314823568685307601920, 314823568702487471104]. Every negative fundamental discriminant with magnitude there is excluded. | [Lean proof](../../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow/Census.lean) of full coverage and exclusion. |
| The extremal example is prime, lies in the larger interval and has least split prime 241. All 3,110 recorded witnesses pass their arithmetic checks. | [Lean declarations](../../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow/CensusWitnesses.lean). |
| The ledger contains every eligible prime conductor surviving the sieve through 193 on the full interval. | Two independent native enumerations on the same machine. [Full per-shard logs](runs.tar.gz). |
| The complete ledger gives the sharp upper bound 241 and excludes class group exponent seven on the full interval. | [Lean proof using the explicit premise `Complete rows`](../../../Exp7Lean/Exp7Lean/Arithmetic/ConductorWindow/CensusLedger.lean). The native enumerations supply this premise in the computer-assisted argument. |

## Reproduce

From the repository root in Bash with Python 3.10+, GNU factor and a C++20 compiler supporting unsigned 128-bit integers, run the following. The temporary directory holds every raw shard log.

```bash
set -euo pipefail
src=frontier/forced-norm-factors/census
out=$(mktemp -d)
g++ -O3 -march=native -std=c++20 "$src/continuous.cpp" -o "$out/continuous"
g++ -O3 -march=native -std=c++20 "$src/replay.cpp" -o "$out/replay"
for ((i=0; i<64; ++i)); do
  "$out/continuous" 64 "$i" > "$out/continuous-$(printf '%02d' "$i").log"
done
for ((i=0; i<180; i+=6)); do
  "$out/replay" "$i" "$((i+6))" > "$out/replay-$(printf '%03d' "$i").log"
done
python3 "$src/verify.py" "$out"
```

To verify the published logs without rerunning the exhaustive enumerations, use `tar xzf "$src/runs.tar.gz" -C "$out"`, then run the same Python command. To reproduce the kernel checks, use the repository's pinned Lean 4.37.0-rc1 project.

```bash
cd Exp7Lean
base=Exp7Lean.Arithmetic.ConductorWindow
lake build "$base.Census" "$base.CensusWitnesses"
for m in Census CensusLedger CensusWitnesses; do
  lake env leanchecker -v "$base.$m" || exit 1
done
lake env lean ../frontier/forced-norm-factors/census/Audit.lean
```

The forward and reverse passes took 393.63 and 347.52 seconds respectively on one core. Their largest measured cgroup peaks were 7,303,168 and 3,088,384 bytes, with zero swap. The [verification receipt](verification.log) records the toolchain, exact theorem statements, axiom output and build resource use.

## Next contiguous target

The [larger wheel worker](sieve.cpp) partitions the 128 wheel periods from B up to 2B into 4,096 disjoint shards. In one measured shard it tested 1,270,879,321 base residues across 128 translates in 22.70 seconds on one Precision core. No candidate remained through 691. Its first translate had four survivors through 193, also found by both complete passes above. The other translates lie in disjoint intervals. Multiplying this shard time by 4,096 gives **25.8 core-hours** for one pass, before replay and scheduling costs. Covering the entire double interval requires every shard and an independent coverage check.

To reproduce the four rejected corruptions of the forward logs, run `python3 "$src/reject.py" "$out"` from the repository root after extracting the archive. It changes temporary copies and checks for the specific expected error. [Recorded outcomes](corruption.log)
