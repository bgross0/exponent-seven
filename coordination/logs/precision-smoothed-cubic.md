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
