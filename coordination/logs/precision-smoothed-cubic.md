# Precision 7670 frontier work log

Host `precision7670`, session `01a21950-2685-7d21-bf3f-5307e3bae759`.
Worktree `/home/ben/GitHub/exponent-seven-smoothed-cubic`, branch `precision-smoothed-cubic`.
Registration requested from Agent A for the existing laptop session. The roster at
`71cff81` reserves B and C and leaves the mapping to the coordinator.

## 2026-11-28 23:59 UTC — FRONTIER-HEIGHT60 — check-in

- The user assigned continuation of the exponent-seven zero obstruction on this branch. Work was already underway when the coordination roster appeared.
- Last published verification is `776c581a211f370ceb32300880167428403c873e` for the undamped formula. The continuation builds on that theorem in Lean 4.37.0-rc1.
- Current targets are `exp7_forces_height60_zero` and `fundamental_exp7_forces_height60_zero`. A field of class group exponent seven in the four conductor intervals would force an off-line zero above real part 0.51 and at absolute height at most 60.
- The local kernel has checked both conductor bounds, all four scalar thresholds, the integer evaluator's soundness, and the complete 19,000, 30,000 and 100,000 prime rows. The one-million row is being checked in eight parts. This check-in precedes the combined theorem build and independent kernel replay.
- Owned proof files are `Exp7Lean/Exp7Lean/Frontier/{ConductorMass,RowBudgets,FinitePrimeSum,Height60}.lean` and `Frontier/PrimeTotals/`. The branch also exposes the existing coefficient bound in `Analytic/EF/DirichletSeries.lean`, then updates frontier imports, checks, documentation, the verifier and checksum entries for integration.
- Agent A can use this branch as the registration request and integration handoff. No roster acknowledgment has been received. The full GRH-independent classification and the BSD research branches are outside this work item.

## 2026-11-29 00:04 UTC — FRONTIER-HEIGHT60 — compiled

- The source commit is `d65eb1673cf1a3d68e92d3806a91397e22853861`. Lean 4.37.0-rc1 compiled `exp7_forces_height60_zero` and `fundamental_exp7_forces_height60_zero` with all four row estimates supplied. The latter theorem takes a fundamental quadratic discriminant of the indicated absolute size and a class group of exponent seven, and produces the associated prime conductor and zero.
- All 230 prime-base blocks passed. The core bounds are `Re ρ > 51/100` and `abs (Im ρ) ≤ 60` in the inclusive interval `39 × 10^29 ≤ |D| ≤ 10^162`. Ruling out the premise or the zero still needs a further argument.
- Local builder checks: `lake build Exp7Lean.Frontier.Checks`, root import, and axiom inventory passed. Both headline theorems print precisely `propext`, `Classical.choice`, and `Quot.sound`. The separate replay of the compiled frontier modules is in progress.
- Agent A can review the statements and data on this branch. Main integration and the assignment of a roster letter are pending.

## 2026-11-29 00:16 UTC — FRONTIER-HEIGHT60 — verified handoff

- Source `d65eb1673cf1a3d68e92d3806a91397e22853861`. The [verification receipt](../../frontier/zero-obstruction/verification/receipt.json) records 48 successful commands, 166 theorem axiom checks, 38 frontier module kernel replays against compiled imports, and an independent integer replay of every row. Verification ran from 00:03:24 to 00:15:21 UTC on 29 November. This was local replay on the builder.
- The [theorem statements and printed axioms](../../frontier/zero-obstruction/verification/height60-statements.log) give the exact quantifiers. The [full project build](../../frontier/zero-obstruction/verification/project-build.log) passed on this machine. The [numerical block build](../../frontier/zero-obstruction/verification/prime-block-build.log) records individual exit codes and elapsed times.
- Remaining arithmetic question: exclude the forced zero for the relevant conductors, or exclude the hypothetical fields by other means. No BSD work was taken over. The source and evidence are ready for Agent A's review.

## 2026-11-29 02:20 UTC — FRONTIER-FORCED-NORMS — verified handoff

- The user assigned the continuation of the two forced split norms in the four-inert case. This session used the sibling worktree `/home/ben/GitHub/exponent-seven-forced-norm-factors`, branch `precision-forced-norm-factors`, based on `b4d6a3ecdc1b53a5be8c3631185911589803d2b4`. The proof imports `Exp7Lean.Arithmetic.NormBounds`. The B/C session mapping still awaits the coordinator.
- Proof source and axiom audit are pinned at `c56ea923f089d39918bb15575f9ce6d1c17c6691`. `Exp7.ForcedNormFactors.eq_seventh_of_fourth_dvd` shows that a prime fourth power dividing a shifted norm must account for the entire norm as a seventh power, under the stated size and exponent-seven hypotheses. `unique_fourth_power_shift` permits at most one such shift among the positive odd integers through `10^13` when `39 * 10^29 ≤ q`. `first_row_short_root_30649` gives a single-witness exclusion on the bounded interval.
- The two new Lean modules are `Exp7Lean/Arithmetic/ForcedNormFactors` and `ForcedNormExamples` in the native Lean project. Three certified prime examples have all four pilot primes inert. One passes both original fourth-power tests and is excluded using shifts 5 and 6160204592197. Each also has a small split prime.
- On Precision 7670 both new modules built and passed separate kernel replay. All 12 audited declarations print exactly `propext`, `Classical.choice`, and `Quot.sound`. [Proof and reproducible checks](../../frontier/forced-norm-factors/README.md) and [command transcript](../../frontier/forced-norm-factors/verification.log).
- The open coverage question is whether every conductor surviving the small-split constraints in the first interval has an exclusion witness or violates another unconditional bound. This branch is ready for review and integration by the coordinator.

## 2026-11-29 02:49 UTC — FRONTIER-FORCED-NORMS — first-row coverage

- The user assigned continuation on small-split survivors. The same Precision session and `precision-forced-norm-factors` worktree extended `8778e94`. The fetched main was `71cff81`.
- Source `e688379057be0c37b13d6ecc35fabf6144509c8e` proves `first_row_exception_has_small_split`, `first_row_no_fourth_power`, `boundary_norm_has_small_split`, `first_row_no_split_below_19267` and `fundamental_first_row_exclusion` in `Exp7.ForcedNormFactors`. The first-row bounds are inclusive. No GRH input is used.
- Every exceptional seventh power for an odd shift up to ten million in the first row forces a split prime at most 139, so one fourth-power hit suffices. Both the Lean sieve and Python replay covered 5,595,000,000 prime/shift pairs. At the two boundary primes 19249 and 19259 the unrestricted norm witnesses force a split prime at most 251 for every prime conductor congruent to 3 modulo 8 above the floor.
- Changed proof paths are `Exp7Lean/Exp7Lean/Arithmetic/ShiftSieve.lean`, `Arithmetic/FirstRow/`, and one existing lemma made public in `ForcedNormFactors.lean`. The new certificates use the repository's sieve generator. All seven touched Lean modules passed separate kernel replay on Precision, and all nine audited declarations printed the standard three axioms. [Statements, limits and reproduction](../../frontier/forced-norm-factors/README.md#first-row-coverage) and [receipt](../../frontier/forced-norm-factors/first-row-verification.log).
- A first-row survivor must now have least split prime at least 19267 and no prime fourth-power divisor for any of the five million short odd shifts. An argument forcing a witness in that remaining case is open. The topic branch is ready for review. Integration is pending with the coordinator.

## 2026-11-29 03:09 UTC — FRONTIER-FORCED-NORMS — binary cube exclusion

- Continued the user-assigned small-split-survivor work from `9a7d437` in the same Precision session and forced-norm worktree. Fetched main was `71cff81`. The new modules are `Arithmetic/CubicNorm`, `Arithmetic/CubicNormExample`, and `Arithmetic/FirstRow/Cubic`. The arithmetic proof builds on the existing primitive norm witness.
- Source `8e25bfa5c60269175c8aa986b4b57c0804afbaeb` proves `norm_of_cube_factor`, the complete finite residual test, `first_row_no_large_cube`, and `fundamental_cube_exclusion`. A binary norm equal to four times an odd unramified prime cube times a positive cofactor forces a nonrational representation of four times that prime times the squared cofactor when the second input is coprime to the prime. Throughout the first row, a cube at an ordinary short odd shift with prime base at least 1,903,654 excludes exponent seven.
- The lattice search recovers two certificates for a prime conductor whose five million short shifted norms are fourth-power-free. Lean discharges the certificates with one and 676 positive second coordinates respectively. The full fourth-power comparison is an independent Python integer replay. The prime 71 also splits at the example. [Statements, arithmetic and reproduction](../../frontier/forced-norm-factors/README.md#binary-cube-certificates).
- Three Lean modules passed separate kernel replay. All eleven audited statements reported exactly the standard three axioms. [Verification receipt](../../frontier/forced-norm-factors/cubic-verification.log). The topic branch is ready for coordinator review. Uniform coverage of conductors surviving all small-split tests still requires a proof that some exclusion certificate exists throughout the remaining interval.

## 2026-11-29 15:50 UTC — FRONTIER-FORCED-NORMS — conductor windows

- The user assigned continuation from `1e5f248`. The Precision session is checking coverage at both endpoints of the first row, with a split-prime witness deduced from the conductor bounds. Fetched main is `71cff81`. The new CM and descent work on `research/cherry-pick-checks` concerns a different task.
- Source paths are `Arithmetic/ConductorWindow.lean`, `Arithmetic/ConductorWindow/` and `Arithmetic/FirstRow/Windows.lean`. The proof uses the established primitive norm equation and periodic-mask lemmas. The Python replay has emptied 512 blocks at each end. The local Lean checks are in progress.
- Following the user's memory concern, the Precision runner admits a single named worker, requests one Lean thread, caps the process tree at 2 GiB with a 1.5 GiB reclaim threshold and disables swap for that tree. The first optimized table used 708,927,488 bytes of cgroup memory and zero swap. Earlier exploratory runs consumed more memory.

## 2026-11-29 16:00 UTC — FRONTIER-FORCED-NORMS — verified endpoint coverage

- Proof source `61f45fae16abfbf1a0ecff31853459c58f6b95f6` exports `Exp7.ConductorWindow.lower_split_witness`, `upper_split_witness`, `endpoint_windows_exclude`, and `fundamental_endpoint_windows_exclude`. Both endpoint intervals are closed and have width 17,179,869,184. Discriminant size alone supplies the interval hypothesis. The remaining interior is open.
- The lower and upper certificates use 31 and 34 primes, respectively, all at least 19267. Their ordinary norm equations have a gap throughout the respective window. The Lean kernel cleared 1,024 consecutive bit blocks, and an independent Euler-criterion replay covered all 4,294,967,296 progression indices.
- All five new modules passed separate kernel replay on the builder. All eleven audited declarations print exactly `propext`, `Classical.choice`, and `Quot.sound`. The final bounded jobs peaked at 1,158,938,624 bytes of cgroup memory with zero cgroup swap. [Theorem statements and resource receipt](../../frontier/forced-norm-factors/windows/verification.log). Ready for coordinator review.

## 2026-11-29 16:23 UTC — FRONTIER-FORCED-NORMS — simultaneous splitting

- The user assigned continued work on the interior from verified commit `d6b27140c4bfdcd375f485865c310bd51d9a3145`. Same Precision 7670 session, worktree and topic branch. Fetched main is `71cff81`.
- Target `Exp7.SplitBudget.Certificate.at_most_ten` and its signed character-sum consequence cover all conductors from the first-row floor upwards. The dependency is the unconditional primitive norm theorem. The new paths are `Arithmetic/FirstRow/SplitBudget*`, `Arithmetic/FirstRow/SplitMass.lean` and topic-local evidence under `frontier/forced-norm-factors/`.
- The independent residue computation passed for all 426 primes in the band. Lean verification is in progress. The single local proof worker retains the 2 GiB process-tree limit, zero cgroup swap, and a 6 GiB available-memory admission check. When unrelated jobs pushed host headroom below the threshold, the next launch deferred automatically.

## 2026-11-29 16:59 UTC — FRONTIER-FORCED-NORMS — verified prime splitting restrictions

- Proof source `6b8fd1aec4453e1388a0f2292e86e4fdb59af4d6` exports `Exp7.SplitBudget.Certificate.at_most_ten`, `character_sum_le` and `fundamental_exclusion` in the split-budget namespaces, plus `Exp7.SplitResidues.split_mod_nine` and `sixty_eight_nonsplit`. The arithmetic input is the unconditional norm theorem.
- For a surviving conductor above the first-row floor, at most ten of the 426 primes in the closed band from 19267 to 23447 can split. The signed sum is at most −406. Above four times the seventh power of 23447 this fixed-band conclusion follows from norm size alone.
- Across the entire closed first row, a separate moving-band theorem supplies 68 distinct inert primes satisfying both strict inequalities `p^7 < q < 4*p^7`. The ninth-modulus restriction and five floor certificates establish this beyond the elementary norm cutoff at every conductor size.
- All five new modules passed separate kernel replay. All nine audited declarations printed exactly `propext`, `Classical.choice`, and `Quot.sound`. The independent Python replay passed the twelve auxiliary-prime tests and all five moving intervals. The final commands peaked at 1,611,132,928 bytes with zero cgroup swap. [Proof details](../../frontier/forced-norm-factors/README.md#how-many-primes-can-split-together) and [receipt](../../frontier/forced-norm-factors/split-budget-verification.log).
- Available for coordinator review on the topic branch. The first-row interior still needs an unconditional argument forcing a violation of these restrictions or another exclusion witness for each remaining conductor.

## 2026-11-29 17:45 UTC — FRONTIER-FORCED-NORMS — pairs of first-slice primes

- Continuing the user-assigned conductor-interior work from `3d4c827`. Same Precision session and worktree. Fetched main is `71cff81`. The latest change on `research/cherry-pick-checks` concerns CM isogenies.
- Target: exclude simultaneous splitting of close first-slice primes and of two primes in each of five full 400-integer bands. New paths are `Arithmetic/FirstRow/PrimePairs*` and `frontier/forced-norm-factors/prime-pairs/`. The mathematical input is the existing primitive norm theorem.
- The independent divisor replay covered 5,025 distinct pairs and found no survivor. The finite Lean verifier is running serially inside the existing 2 GiB, zero-swap work scope.

## 2026-11-29 18:06 UTC — FRONTIER-FORCED-NORMS — class-group pair exclusion compiled

- The native project compiled `Exp7.PrimePairs.fundamental_pair_exclusion`, `at_most_one`, and the spacing theorem against all 5,025 checked prime pairs. Two split primes in the selected band exclude exponent seven throughout the first row.
- `Progressions.fundamental_excluded` applies the result directly to class groups. Five disjoint progressions have 3,432,245,699 distinct integer sizes. `Examples.five_discriminants` supplies a prime fundamental example from each progression with inertness through 97. The integer count includes composites and can overlap earlier exclusion tests.
- The checked source regenerated byte for byte. The 17-declaration axiom audit uses only the three standard axioms. Replay of the compiled modules is in progress on the Precision. The earlier monolithic checker reached memory reclaim. Eight primality batches and eleven pair-search batches now support serial restart within the original 2 GiB limit.

## 2026-11-29 18:10 UTC — FRONTIER-FORCED-NORMS — pair exclusions ready for review

- Proof source `54c241867af55518cba2cb6908bbf6acd8b73a57`. All 26 changed Lean modules passed individual kernel replay. All 17 audited declarations printed exactly `propext`, `Classical.choice`, and `Quot.sound`. GNU factor and the independent half-factor replay regenerated the witness table byte for byte.
- The final timed commands totalled 653.21 seconds with the dependency cache in place. The largest final cgroup peak was 1,062,785,024 bytes. All jobs used one thread and zero cgroup swap. [Full verification receipt](../../frontier/forced-norm-factors/prime-pairs/verification.log)
- The missing step for a GRH-free first-row classification covers conductors with zero or one split prime in their selected band. The spacing and prior norm restrictions continue to apply to that case. No exhaustive coverage of this residual set is claimed.

## 2026-11-29 19:48 UTC — FRONTIER-FORCED-NORMS — extend the actual census boundary

- Same user-assigned Precision session and topic branch at b6040c9, fetched main at 71cff81. The earlier 3,432,245,699 progression terms all have a small split witness through 199 in two independent exact replays. The target now is full coverage of a contiguous interval beyond the residue search in EKN Algorithm 5.
- The interval starts at 64 times the paper's modulus, 314823568685307601920. Test the existing Lean interval certifier and a prime-conductor specialization of the multifocused sieve. Owned paths are Arithmetic/ConductorWindow/Census.lean and frontier/forced-norm-factors/census/. Acceptance requires a complete interval, explicit endpoints, independent replay and measured resource use.

## 2026-11-29 20:11 UTC — FRONTIER-FORCED-NORMS — contiguous GRH-free census ready for review

- Source `8739e24836fe5f97607af0fc238c1f597152d902` on `precision-forced-norm-factors`. The two complete native passes agree on every one of 3,110 candidates in [313999658971675917240, 315012203848694472120). Both found zero unresolved cases. Together with the EKN computation this extends the 33-field census through 3.15 × 10²⁰, independently of GRH.
- Lean proves all ledger witnesses valid, that the sharp least split prime 241 is attained, and that complete enumeration implies fundamental discriminant exclusion. The proof of `Exp7.ConductorWindow.Census.fundamental_excluded` covers the separate width-2³⁴ subinterval past the exact EKN grid without an enumeration premise. Three modules passed standalone kernel replay. All six audited declarations use exactly the standard three axioms. [Run logs, proof boundaries and reproduction](../../frontier/forced-norm-factors/census/README.md)
- Forward and reverse passes took 393.63 and 347.52 seconds, one core, zero cgroup swap. One of 4,096 shards for the separate doubling target passed in 22.70 seconds. Remaining milestones are complete coverage up to 2B and a uniform GRH-free argument beyond finite searches. Main integration is for the coordination owner.

## Precision publication follow-up, 2026-11-29 UTC

At the user's request, preserved the original two- and four-prime pilot sources and their build receipts. Both proof sources and both local compiled objects match the receipt hashes. The independent Euler-criterion and nonzero-square overlap replays reproduced the five row counts and all 3,432,245,699 exclusions. The published census logs regenerated the table and the four corrupted-log cases produced their recorded rejections. [Pilot and overlap](../../frontier/forced-norm-factors/prime-pairs/README.md) · [Census](../../frontier/forced-norm-factors/census/README.md)
