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
