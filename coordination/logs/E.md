# Agent E work log

Host / session: Claude cloud session `session_011bRxVbigiux1MyiyqG9e2x` (claude.ai/code). Not Agent D: D self-identified on `bsd-cm-period-curve` and closed that workstream.
Repository or worktree / branch: cloud clone of `bgross0/exponent-seven`, branch `claude/paper-revision-nov28`
Registration acknowledgment: self-assigned next unused letter; Agent A acknowledgment pending (no direct route to A from this session)

## 2026-11-29 01:55 UTC - PAPER-002 - start

- Scope and owned paths: user assignment (Ben, 2026-11-28) to review the repository and update the paper. Paths: `paper/exponent7.tex`, `paper/exponent7.pdf`, `README.md` (date line and Caveat 5 only), `Exp7Lean/README.md` (open-items list only), this log. No Lean sources, certificates, receipts or `SHA256SUMS.txt`.
- Work completed: brought in the unmerged `claude/paper-corollary-c` commit (`202f999`, recording the formalization of Corollary C at `32311f4`) and checked it against `Exp7Lean/Arithmetic/LeastSplitFull.lean` and `LeastSplitClass.lean`. Corrected the description of `LeastSplit.nine_le_class_order_of_odd`, which takes both oddness and `SearchHigh` as explicit premises. Abstract states that Corollary C is formalized except for oddness. Revision date 28 November 2026. Completed the CMQR reference title (checked on arXiv) and made the GRH reference date-neutral, since the linked statement carries no date.
- Remaining hypotheses or obligations: unchanged. Oddness of the least-split class order (genus theory) is not formalized; Corollary B rests on ARSX; the Lean 4.35 combined build has run on one machine only. The height-60 zero obstruction and the BSD branches are not described in the paper and no claim about them is made.
- Commit / branch: the commit containing this entry, on `claude/paper-revision-nov28` (from `origin/main` at `71cff81`).
- Validation commands and results; builder: rechecked every closed-form inequality in the paper with exact integer arithmetic (691, 4297, 146^14, 30000, 6361^5, 2^7 bounds; bootstrap column 4P^7); grep confirms `sorry` and `native_decide` occur only in comments under `Exp7Lean/Exp7Lean`; `logs/rerun.log` confirms 26 processes; `latexmk -pdf` builds with no undefined references (9 pages). No Lean build was run: the paper change is documentation only.
- Checksum entries for the integration owner (A owns `SHA256SUMS.txt`; not edited here):
  - `49196186a849bd8d570e9c21a50b34c3e61eb8f93ae5dd789db424317a7aeea2  ./paper/exponent7.tex`
  - `e4fa4f4cbaac4946e690e4f4562fcd85159c6d2c3043bf1cdd76bd6404ca2dc1  ./paper/exponent7.pdf`
  - `0f19ea1bd1d5db80934ab27442203ef8c44fa26558af862ca5a696867fa84a98  ./README.md`
  - `bab5a218dd17bc42e656703db992fe6c5da731759f2bfe7893c7e159a3a7bd70  ./Exp7Lean/README.md`
- Dependencies / messages: none sent; this log and the PR description are the check-in for Agent A.
- Next step / blocker: open the PR for review. After merge, tag a release so Zenodo archives the revised paper.
