# Closeout overlap review

Audit snapshot: `2026-11-28T23:51:28.022510+00:00`. Repository: `bgross0/exponent-seven`.
Proof commit: `80f686513d3b1112d289864e95a3da5c852d10b7`. Parent: `116c75221a7f6a5ff4ffcd75d9debd9dccf1842c`.
This audit was completed before publishing the final documentation closeout.
The broader audit of the original proof commit was performed after that
commit's publication; this report does not change that chronology.

## Mechanical comparison

Fetched all 32 published branch heads. Compared the complete 68-path
workstream, including its final handoff/check-in artifacts, with all 31 other
branches. None contains any of those added paths, none changes those paths
relative to its common ancestor with the arithmetic base, and none contains
an identical new Lean source blob under an alternate filename.

The fresh open-PR listing contains #6 through #11. PR #11 is this workstream.
The other open PRs have no changed-file intersection with this package:

| PR | Head branch | Changed files from PR merge base | Shared paths |
| --- | --- | --- | --- |
| #6 | `bsd-coordinated-handoff` | 51 | None |
| #7 | `bsd-lean-certificate-proofs` | 49 | None |
| #8 | `bsd-arithmetic-identification` | 25 | None |
| #9 | `bsd-class-group-seven` | 23 | None |
| #10 | `bsd-ring-class-foundations` | 49 | None |

PR #9 and PR #10 are the required ancestor stack. Their arithmetic exports
are reused by this package. This comparison is a file/commit audit, not a
claim of exclusive ownership of every related research question.

## Review of related mathematical scope

- At `42521920`, `research/bsd-formal/BSDCMPeriods.lean` proves finite
  cyclic character-period identities for supplied `Fin 7` vectors. Its
  header leaves constructing CM points and identifying their evaluations
  open. These are different results from the actual complex period lattices
  and Weierstrass parametrization in this package.
- At the same commit, `BSDHorizontal71.lean` proves exact `Phi_2` equations
  for a supplied seven-root family over the completed quadratic order at
  433. It expressly leaves class-polynomial provenance and geometric
  isogeny interpretation open. `BSDOrdinary.lean` handles the fixed E389/E433
  models and ordinary roots, rather than the present lattice-derived curves.
- `bsd-arithmetic-comparison` at `efe135c9` concerns written Selmer/regulator
  comparisons; its two comparison READMEs say those arguments are not Lean
  formalizations. `bsd-projection-certificates` at `260370b4` records exact
  projection calculations and explicitly claims no new Lean theorem.
- `precision-smoothed-cubic` at `776c581a` develops L-function/Haar explicit
  formulas under `Exp7Lean/Exp7Lean/Frontier/`. Its objective and source
  paths are separate from this CM construction.

The source review found no competing published implementation of the actual
ideal-lattice, Weierstrass bijection, analytic `j`-descent, or representative
curve-point maps. The future geometric `Phi_2` and class-polynomial comparison
is a shared research objective and must be coordinated before new work begins.

## New coordination commits and cloud handoff

Since the earlier audit, `main` advanced from `6b2ee72` to
`71cff815e71002ce4ef114a4be0bdabf83f7f58a`. The intervening `4397baf` and `71cff81`
add the agent protocol, roster, log template, Agent A log, checksum entries,
and a timestamp correction. These changes do not modify this proof package.

This session read that protocol and publishes
[`coordination/logs/D.md`](../../coordination/logs/D.md) as the self-identified
cloud session's closing check-in. Agent A acknowledgment is pending. The
shared roster and root checksum manifest remain with the coordinator;
[`verification/closeout.sha256`](verification/closeout.sha256) supplies the
package entries for the integration handoff. No new proof task is claimed.

The preserved local `bsd-cm-ideal-action` checkout is a superseded six-file
draft, all of whose proof content is incorporated into `80f6865`. Three files
are identical; two have compilation fixes; the Weierstrass draft is extended
by the completed proof. Its data-audit document is incorporated as well.
No unique predecessor proof was found. It is not another published branch.

## Limits and evidence

This audit cannot inspect unpushed work on other machines. Publication of
the check-in does not establish delivery or acknowledgment by Agent A.
The separate read-only reviewer checked the mathematical overlap, handoff
claims, predecessor content, and original source/log hashes. No new kernel
replay is claimed for these documentation-only changes.

The [closeout receipt](verification/closeout.json) records the full branch
snapshot, per-branch results, PR metadata, and matching original proof/log/
object hashes. The original [verification receipt](verification/receipt.json)
is preserved unchanged. The final publication is verified separately by
matching the remote commit/tree to the local committed tree.

## Exact branch snapshot before closeout publication

| Branch | Commit |
| --- | --- |
| `bsd-arithmetic-comparison` | `efe135c95f20ae38e8b761529be73dd7d0382c67` |
| `bsd-arithmetic-identification` | `42521920ce4b38bddf458128b61d389f27b14313` |
| `bsd-class-group-seven` | `21249a546408f0b82a28f399dc8d0bfda4fa0531` |
| `bsd-cm-period-curve` | `80f686513d3b1112d289864e95a3da5c852d10b7` |
| `bsd-coordinated-handoff` | `cf84450fb80b673c9b32c5abb71d7e26d4e87957` |
| `bsd-de-rham-preparation` | `704a86d0f48f0f037d327ee9339a7e211e1a2652` |
| `bsd-derived-localization` | `46ca3323b6b8f10f2334925220a5c75a487a2bfb` |
| `bsd-finite-log-coordinate` | `29eaf5a02bff8907b9914cdf71221da8bb6e6896` |
| `bsd-lean-certificate-proofs` | `72e9f63708fbe3b48342de296a60979e32bb8c31` |
| `bsd-localization-audit` | `12c58ddf46ebd89141d4392b519ca7ae533e67ea` |
| `bsd-projection-certificates` | `260370b41e0849003b3e5ac94381042fa03b757e` |
| `bsd-ring-class-foundations` | `116c75221a7f6a5ff4ffcd75d9debd9dccf1842c` |
| `bsd-second-pilot-criterion` | `f3742fbf6ae1915cc35def76d2bc3937bebfda1e` |
| `bsd-tame-trace-computation` | `0667f5e23fa33a4cfc09ccd80abaedc94c9d5297` |
| `chebyshev-tail-sums` | `15f43ef547dfd7e177211cf8e9676b0d6938a6c0` |
| `claude/paper-corollary-c` | `202f999e6942b14f5b558bb484d9f7afffef4625` |
| `claude/paper-lean-status` | `511b89ab86a8fc5177e2e409f96e1b320dad851d` |
| `docs-global-theorem` | `fb9682389a38c37cb6702e0d54329e888eced528` |
| `explicit-formula-wip` | `901e70dfd19dc3e92b143d653645bc1b94825b5f` |
| `finite-bridge-30000` | `638c6d9f03db1913b59602c0893fb3f1c71b17e3` |
| `frontier-zero-obstruction` | `a4e01114ef231c168e8da06501c3aa3c72284e52` |
| `grh-certificates435-precision7670` | `b8af22a977bcd563945430f1e4e10c414ae9b259` |
| `grh-final435-precision7670` | `47ff2729f4949ee4efbccd8f418fc57175c349b4` |
| `grh-import-audit` | `248889f68a9a399ac1c4a011f89af1c4aa87ecd3` |
| `grh-main435` | `e06ad0533fe2dcea806226b8c6297abe0aeebc9e` |
| `grh-worker-precision7670` | `61545c94e9f95befa64c5408501733f412064618` |
| `haar-inert-tail` | `7426440eb5c21d238a7ac10076a968575aae6385` |
| `independent-audit` | `a2e60b93701a9344f4dbf01cc3c52af0bd4814c9` |
| `lean-sieve-handoff` | `412bfde950e0af8ab53b62016663349ec311b8ec` |
| `main` | `71cff815e71002ce4ef114a4be0bdabf83f7f58a` |
| `precision-smoothed-cubic` | `776c581a211f370ceb32300880167428403c873e` |
| `sieve-reduction-audit` | `7518c520e73174bd8cb3a18c131ede0d44976722` |
