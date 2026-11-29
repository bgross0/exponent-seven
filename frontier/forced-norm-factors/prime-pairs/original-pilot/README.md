# Paired split primes in the first conductor interval

These standalone Lean modules import `Exp7Lean.Arithmetic.TwoSplitPrimes` from the exponent-seven checkout at `b4d6a3ecdc1b53a5be8c3631185911589803d2b4`. The toolchain is Lean 4.37.0-rc1.

For `39 × 10^29 ≤ q ≤ 10^32`, `Exp7.FourPrimeExclusion.atMostOneSplit` proves that if `Exp7.IsExp7 q`, at most one of 30593, 30631, 30637 and 30643 splits. The predicate uses the project's quadratic character. The conclusion allows zero or one split prime from this list.

For each splitting prime `p`, the project supplies `4p^7 = x² + qy²` with positive `y`. For these four primes the lower bound for `q` forces `1 ≤ y ≤ 5`. A second prime `r` gives `4r^7 = u² + qv²`, with the same bound on `v`. For fixed `y,v`, the positive sum `s = xv + uy` divides the absolute value of `Δ = 4p^7 v² − 4r^7 y²`. Each of the 150 cells has nonzero `Δ`. Given `s`, the equations recover `x = (s²+Δ)/(2vs)` and `u = (s²−Δ)/(2ys)`. The checker tests the recovered equations and interval in integer arithmetic. Lean proves that every genuine witness occurs in the enumeration and verifies the complete determinant factorizations using primality certificates.

| Prime pair | Candidate integers in the interval |
| --- | ---: |
| 30593 and 30631 | 1 |
| 30593 and 30637 | 0 |
| 30593 and 30643 | 1 |
| 30631 and 30637 | 0 |
| 30631 and 30643 | 1 |
| 30637 and 30643 | 7 |

Every listed candidate has a factor of 2, 3, or 13. The first pair is also supplied in a separate short module, `PairedNormPilot.lean`. It checks the sole candidate and exhibits both of its norm witnesses.

To rebuild one module from the pinned project's `Exp7Lean/` directory with the specified toolchain on `PATH`, set `PILOT_DIR` to the absolute directory containing these sources and export it. Then run

```sh
lake env sh -c 'cd "$PILOT_DIR" && lean -j 3 -R . -o FourPrimeExclusion.olean FourPrimeExclusion.lean'
lake env sh -c 'export LEAN_PATH="$PILOT_DIR:$LEAN_PATH"; leanchecker -v FourPrimeExclusion'
```

The checked Lean sources contain all arithmetic witnesses. The logs in this directory record compilation and local kernel replay.
