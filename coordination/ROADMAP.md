# Shared agent roster and roadmap

Coordinator: **Agent A**. Initial snapshot: **2026-11-28 23:42 UTC**.
Read this file from `origin/main` after fetching. Log timestamps and exact commit
references take precedence over assumptions about activity. An old check-in is
stale information, not automatic release of a task.

## Roster

| Agent | Host / session | Assignment | Registration |
| --- | --- | --- | --- |
| A | `zlab`; `01a21d9d-1872-76b1-94bb-903ee8234367` | Establish coordination and reconcile ownership; new mathematical work paused | Confirmed by this session |
| B | `laptop` (Precision 7670); session to be identified | Report current work before assigning new scope | Reserved, not acknowledged |
| C | `laptop` (Precision 7670); session to be identified | Report current work before assigning new scope | Reserved, not acknowledged |
| D | Cloud; session and environment to be identified | Report current work and handoff requirements | Reserved, not acknowledged |

A works in `/home/zlab/GitHub/exponent-seven`, currently on `main`.
B/C are placeholders for the two existing laptop agents, not new agents to
launch. The coordinator assigns B/C to exact sessions after identification.
Further distinct sessions take the next unused letter after acknowledgment.

## Contact and acknowledgment

- A: local `codex queue --thread 01a21d9d-1872-76b1-94bb-903ee8234367 --message '<message>'`
  on `zlab`, under the owning account. This command exists locally; inbound
  end-to-end delivery has not yet been tested.
- Laptop: tailnet name `laptop`, online when checked. SSH as `zlab` was rejected;
  the correct login and the remote CLI capability are pending confirmation.
- Cloud: not identified in the Codex Cloud task list available to A. Do not
  treat this as evidence the user's cloud agent is absent or stopped.
- No B/C/D check-in or message acknowledgment has been received yet.

For a first check-in, send: agent/session identity, host, path, branch, current
deliverable, owned files, dependencies, latest verified commit, unpublished
work, and next intended step. Record the confirmed mapping here.

## Published work observed, ownership not yet reconciled

These are branch observations, not assignments or independent verification of
the newest proofs. They must not be interpreted as permission to duplicate work.

| Area | Last observed ref | Published progress | Remaining work reported by branch |
| --- | --- | --- | --- |
| Frontier | `origin/precision-smoothed-cubic` at `776c581` | Undamped smoothed-row formula and `zeroRow_height60_of_margin` | Conductor-only mass bounds; Lean prime-power sum and row-margin certificates; interval and discriminant assembly |
| BSD arithmetic | `origin/bsd-ring-class-foundations` at `116c752` | Actual five-power ring-class tower for discriminant -71 | CM vertices and graph-step identification with ideal-class action; subsequent theta and cohomological interfaces |
| Newer BSD work | `origin/bsd-cm-period-curve` at `80f6865` | Commit titled "Prove actual CM ideal-lattice orbit and Weierstrass curve bridge" | Not yet reviewed here; may supersede obligations in the preceding row |
| Main | `6b2ee72` before this coordination change | Smoothed-kernel normalization and row admissibility | Reconcile and independently verify newer branches before integration |

The coordinator must fetch and confirm current branch tips before scheduling
mathematical work. Numerical row certification is a candidate, not an A claim.

## Active coordination tasks

| Task | Owner | Deliverable / paths | Dependencies | Status / acceptance |
| --- | --- | --- | --- | --- |
| COORD-001 | A | Coordination protocol, roster, log template; `AGENTS.md`, `coordination/`, their checksum entries | User's coordination request | Documents complete; publication is the commit containing this entry, with link and checksum checks |
| COORD-002 | A | Identify B/C/D, record current scopes, verify messaging and acknowledgments | Laptop login; cloud session identification | Blocked on contact details; complete when all three have checked in or have an explicit handoff |
| COORD-003 | A | Reconciled proof dependency roadmap and next assignments | COORD-002 and current branch tips | Pending; every active proof task has one acknowledged owner and a precise interface |

## Integration queue

No new mathematical merge is scheduled by this document. First collect owner
handoffs for the frontier and BSD branches, including prerequisite commits,
theorem signatures, toolchains, verification receipts, and dirty/unpushed work.

When registering proof tasks, use this compact record:

```text
Task ID / owner / status:
Target theorem or deliverable:
Files owned:
Depends on (task IDs, interfaces, commits):
Acceptance checks:
Latest verified commit and evidence:
Next step / blocker / last check-in UTC:
```
