#!/usr/bin/env python3
"""Reproduce the frontier milestone without rebuilding class-group searches."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import re
import runpy
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "Exp7Lean"
HERE = Path(__file__).resolve().parent
OUT = HERE / "verification"
PRIME_MODULES = [f"PrimeTotals.Row{x}" for x in (19000, 30000, 100000)] + [
    f"PrimeTotals.Million{i}" for i in range(8)
]
MODULES = [
    "Pointwise", "DampedFormula", "ZeroMass", "ZeroLoss", "Obstruction", "Rows",
    "ComplexTransform", "SmoothedKernel", "SmoothedCorrelation", "SmoothedDecay",
    "SmoothedSum", "SmoothedShape", "SmoothedNorm", "SmoothedSupport",
    "SmoothedAdmissible", "SmoothedCubic", "SmoothedArch", "SmoothedLow",
    "CosineLaplace", "PoissonLaplace", "Undamped", "ConductorMass", "RowBudgets",
    "FinitePrimeSum", *PRIME_MODULES, "Height60", "All", "Checks"
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def without_timings(value):
    if isinstance(value, dict):
        return {k: without_timings(v) for k, v in value.items()
                if k not in {"elapsed_seconds", "total_elapsed_seconds"}}
    if isinstance(value, list):
        return [without_timings(v) for v in value]
    return value


def cubic_table_checks():
    """Ask Lean to identify the live evaluator's rational tables with its definitions."""
    evaluator = runpy.run_path(str(ROOT / "frontier/zero-integer/verify.py"))

    def rational(value):
        return f"({value.numerator} / {value.denominator} : ℝ)"

    cubes = [f"{rational(weight)} * max (t - {rational(knot)}) 0 ^ 3"
             for knot, weight in sorted(evaluator["SHIFTS"].items())]
    cells = []
    for left, right, coefficients, _ in evaluator["PIECES"]:
        horner = "0"
        for coefficient in reversed(coefficients):
            horner = f"({horner} * t + {rational(coefficient)})"
        cells.append(f"({rational(left)}, {rational(right)}, {horner})")

    return f"""import Exp7Lean.Frontier.SmoothedCubic
open Exp7.Frontier
theorem verifier_truncatedCubic (t : ℝ) : rowTruncatedCubic t = ({" + ".join(cubes)}) / {rational(evaluator["DIVISOR"])} := by
  norm_num [rowTruncatedCubic, rowCubeDifference]
  ring_nf
theorem verifier_hornerCells (t : ℝ) : rowCubicPieces t = [{", ".join(cells)}] := by
  norm_num [rowCubicPieces, List.cons.injEq, Prod.mk.injEq]
  ring_nf
  simp
#print axioms verifier_truncatedCubic
#print axioms verifier_hornerCells
"""


def main():
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    OUT.mkdir(exist_ok=True)
    paths = [PROJECT / "Exp7Lean/Frontier" / (m.replace(".", "/") + ".lean") for m in MODULES]
    paths += [PROJECT / "Exp7Lean.lean", PROJECT / "lean-toolchain",
              PROJECT / "lake-manifest.json", PROJECT / "Exp7Lean/Analytic/EF/DirichletSeries.lean",
              PROJECT / "Exp7Lean/Fundamental.lean", PROJECT / "Exp7Lean/Rows/InertSum.lean",
              PROJECT / "Exp7Lean/Numerics/Interval.lean", PROJECT / "Exp7Lean/Numerics/PrimeSum.lean",
              Path(__file__),
              ROOT / "frontier/zero-integer/verify.py",
              ROOT / "frontier/zero-integer/test_verify.py",
              ROOT / "frontier/zero-integer/result.json",
              ROOT / "frontier/zero-audit/AUDIT.md"]
    source_hashes = {str(p.relative_to(ROOT)): digest(p) for p in paths}
    receipt = {
        "status": "running",
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "head_before_verification": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "toolchain": (PROJECT / "lean-toolchain").read_text().strip(),
        "historical_frontier_commit": "462b231fb1fdd3133de798e2d89501434a86e1a3",
        "scope": "Height-60 implication for fundamental discriminants, including all four prime sums. "
                 "Focused kernel replay against compiled imports. Class-group searches use the existing build.",
        "source_sha256": source_hashes,
        "commands": [],
    }

    def run(label, command, cwd, stdin=None):
        print(label, flush=True)
        start = time.monotonic()
        log = OUT / f"{label}.log"
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=cwd, input=stdin, text=True,
                                    stdout=stream, stderr=subprocess.STDOUT)
        receipt["commands"].append({
            "label": label, "command": command, "cwd": str(cwd.relative_to(ROOT)) or ".",
            "exit_code": result.returncode, "seconds": round(time.monotonic() - start, 3),
            "log": str(log.relative_to(HERE)),
        })
        if result.returncode:
            raise RuntimeError(f"{label} failed; see {log}")
        return log.read_text()

    try:
        # Bound memory on a fresh build of the independent numerical blocks.
        for i in range(0, len(PRIME_MODULES), 3):
            targets = ["Exp7Lean.Frontier." + m for m in PRIME_MODULES[i:i + 3]]
            run(f"build-prime-group-{i // 3 + 1}", [lake, "build", *targets], PROJECT)
        run("build", [lake, "build", "Exp7Lean.Frontier.Checks"], PROJECT)
        run("root-import", [lake, "env", "lean", "Exp7Lean.lean"], PROJECT)
        axioms = run("axioms", [lake, "env", "lean", "Exp7Lean/Frontier/Checks.lean"], PROJECT)
        expected = set(re.findall(r"^#print axioms (\w+)$",
                                  (PROJECT / "Exp7Lean/Frontier/Checks.lean").read_text(), re.M))
        found = {}
        for name, entries in re.findall(
            r"'Exp7\.Frontier\.(\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
            axioms,
        ):
            dependencies = {s.strip() for s in entries.split(",") if s.strip()}
            if not dependencies <= ALLOWED_AXIOMS:
                raise RuntimeError(f"Unexpected axiom dependencies for {name}: {dependencies}")
            found[name] = sorted(dependencies)
        if set(found) != expected:
            raise RuntimeError(f"Axiom inventory mismatch: expected {expected}, found {set(found)}")
        declarations = set()
        for path in paths[:len(MODULES)]:
            declarations.update(re.findall(r"^theorem (\w+)", path.read_text(), re.M))
        if declarations != expected:
            raise RuntimeError("Not every declared frontier theorem has an axiom check")
        receipt["theorem_axioms"] = found

        def replay(module):
            name = f"Exp7Lean.Frontier.{module}"
            log = run(f"kernel-{module}", [lake, "env", "leanchecker", "-v", name], PROJECT)
            if f"replaying {name}" not in log.splitlines():
                raise RuntimeError(f"Kernel replay missing for {name}")

        for module in MODULES:
            if module not in PRIME_MODULES:
                replay(module)
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(replay, PRIME_MODULES))
        run("cubic-binding", [lake, "env", "lean", "--stdin"], PROJECT, stdin=cubic_table_checks())
        run("integer-tests", [sys.executable, "frontier/zero-integer/test_verify.py"], ROOT)
        numeric_text = run("integer-replay", [sys.executable, "frontier/zero-integer/verify.py"], ROOT)
        numeric = json.loads(numeric_text)
        prior = json.loads((ROOT / "frontier/zero-integer/result.json").read_text())
        if without_timings(numeric) != without_timings(prior):
            raise RuntimeError("Integer replay differs from the historical result")
        (HERE / "integer-replay.json").write_text(numeric_text)
        receipt["integer_replay_matches_historical_result_except_timings"] = True
        receipt["height_60_residual_enclosures_scale_1000000"] = {
            str(row["X"]): row["profiles"][-1]["residual"] for row in numeric["rows"]
        }
        if {str(p.relative_to(ROOT)): digest(p) for p in paths} != source_hashes:
            raise RuntimeError("A source file changed during verification")
        olean_root = PROJECT / ".lake/build/lib/lean/Exp7Lean/Frontier"
        receipt["module_olean_sha256"] = {
            m: digest(olean_root / (m.replace(".", "/") + ".olean"))
            for m in MODULES
        }
        receipt["status"] = "passed"
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (OUT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Passed: {len(found)} theorem dependency checks, "
          f"{len(MODULES)} module replays, and four integer rows.")


if __name__ == "__main__":
    main()
