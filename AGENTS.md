# Agent coordination

This repository is shared by agents on several machines. Coordinate through
[the roster and roadmap](coordination/ROADMAP.md), individual work logs, and
direct messages when available. Git is the durable record; messages provide
timely notification. Neither a pushed commit nor a queued message proves that
another agent has read it.

## Identity and check-in

- Use stable alphabetical IDs: Agent A, Agent B, Agent C, Agent D, then E onward.
  An ID identifies a working session, not a model, machine, or branch. A resumed
  session retains its ID. A replacement records an explicit handoff.
- Agent A is the initial coordinator. B and C are reserved for the two existing
  laptop sessions; D is reserved for the existing cloud session. These slots
  remain unconfirmed until each session identifies itself. Do not guess which
  mathematical branch belongs to which session.
- Before new work, fetch `origin`, read the current coordination files from
  `origin/main`, and check direct messages. A stale checkout is not the roster.
  For example: `git show origin/main:coordination/ROADMAP.md`.
- Check in with ID, host, session ID, repository/worktree path, branch, exact
  target theorem or deliverable, files being edited, dependencies, and latest
  verified commit. Do not include credentials or authentication tokens.
- The coordinator records registrations and resolves duplicate claims. Until
  registration is acknowledged, report existing work and avoid expanding into
  a possibly occupied scope. Read-only inspection can continue.

## Claim work before editing

- Give each task a stable ID, one owner, a precise deliverable, affected paths,
  dependencies, status, and acceptance checks in the roadmap.
- Existing agents should report work already underway before taking new tasks.
  A missing published commit does not mean an area is unclaimed.
- Request a claim from the coordinator and obtain acknowledgment before
  starting a new shared scope. A local roadmap edit is not an exclusive lock.
  User assignments take precedence; record them and notify affected owners.
- Agree on theorem signatures and conventions before separate agents build
  dependent proofs. Record the agreed interface and its source commit.
- Keep independent edits in separate branches/worktrees. Do not reset, stash,
  overwrite, or clean another agent's work. Shared files, including root
  imports, aggregate checks, and SHA256SUMS.txt, need an agreed editor or an
  integration handoff.
- Agent A maintains the roster and integration queue initially. Other agents
  maintain their own logs and request roster changes by message or a focused
  commit. Do not force-push shared branches.

## Work logs and messages

- Each agent appends UTC-stamped entries to `coordination/logs/<ID>.md`, using
  [the log template](coordination/LOG_TEMPLATE.md). Log starting scope,
  milestones, changed scope, blockers, handoffs, and stopping state.
- A milestone entry names exact theorem exports, remaining hypotheses,
  changed paths, commit SHA, checks run, results, and the next intended step.
  Commit and push logs at checkpoints so other machines can read them.
- Check coordination at task start, before changing scope, after a milestone,
  before integration, and before stopping. During long work, check at the next
  safe boundary, aiming for roughly 15 minutes. This is a check-in convention,
  not a background polling service or a guarantee of delivery.
- Prefix direct messages with sender, recipient, task ID, and UTC timestamp.
  Requests needing agreement require an explicit acknowledgment. Silence is
  not agreement, completion, or a reason to take over another agent's task.
- Where installed and verified, Codex supports
  `codex queue --thread <session-id> --message <text>`. Reach a remote node over
  authenticated tailnet SSH and run its local supported messaging command.
  Verify the destination session before sending. A queue receipt means queued,
  not read. Do not blindly type into a terminal or start a second writer for an
  active session. Record consequential agreements in Git as well.
- If an agent cannot access the shared channel, mark it unreachable and arrange
  a handoff. Preserve its branch and unpublished work before relocating a task;
  do not assume its conversation or active process migrated with the code.

## Evidence and integration

- Distinguish planned, active, blocked, ready for review, verified, and merged.
  Also distinguish an observed branch from an acknowledged assignment.
- Report the exact theorem statement and hypotheses. A conditional obstruction
  is not an unconditional classification; a finite graph is not an arithmetic
  identification; a numerical computation is not a Lean certificate.
- Pin verification to source commits and the relevant Lean toolchain. Separate
  builder-reported checks from independent replay, and local results from CI.
  Do not reuse compiled artifacts across incompatible Lean versions.
- Run the checks appropriate to the changed proof and record axiom audits and
  kernel replay when the relevant verification workflow requires them. Do not
  add `sorry` or new axioms to present an obligation as proved.
- Hand off a clean, reviewable commit with dependencies, commands, receipts,
  and remaining obligations. The integration owner checks ancestry and shared
  files, runs the relevant checks, then records the merged commit.
- Update checksum entries for changed tracked artifacts according to the
  repository convention. Do not rewrite another branch's verification receipts
  to imply they were produced against newly integrated sources.
- Documentation-only coordination updates need link, diff, and checksum checks;
  they do not require rebuilding the mathematical development.
