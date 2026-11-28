#!/usr/bin/env python3
"""Build, audit, and kernel-replay the actual complex-lattice CM bridge."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from datetime import datetime, timezone


ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "Exp7Lean"
HERE = Path(__file__).resolve().parent
OUT = HERE / "verification"
SOURCE_DIR = PROJECT / "Exp7Lean/CM"
CHECKS = SOURCE_DIR / "Checks.lean"
TARGET = "Exp7Lean.CM.Checks"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_path(module):
    return PROJECT / (module.replace(".", "/") + ".lean")


def without_comments(source):
    """Remove nested Lean comments, preserving newlines and string literals."""
    result, position, depth, quoted = [], 0, 0, False
    while position < len(source):
        pair = source[position:position + 2]
        char = source[position]
        if depth:
            if pair == "/-":
                depth += 1
                result.extend("  ")
                position += 2
            elif pair == "-/":
                depth -= 1
                result.extend("  ")
                position += 2
            else:
                result.append("\n" if char == "\n" else " ")
                position += 1
        elif quoted:
            result.append(char)
            position += 1
            if char == "\\" and position < len(source):
                result.append(source[position])
                position += 1
            elif char == '"':
                quoted = False
        elif pair == "/-":
            depth = 1
            result.extend("  ")
            position += 2
        elif pair == "--":
            end = source.find("\n", position)
            if end == -1:
                end = len(source)
            result.extend(" " * (end - position))
            position = end
        else:
            result.append(char)
            position += 1
            if char == '"':
                quoted = True
    if depth:
        raise RuntimeError("Unclosed Lean comment")
    return "".join(result)


def declarations():
    """Inventory named public theorems, definitions, and named instances."""
    declarations_found = []
    for path in sorted(SOURCE_DIR.glob("*.lean")):
        if path.name in {"Checks.lean", "All.lean"}:
            continue
        namespace, stack = [], []
        for line in without_comments(path.read_text()).splitlines():
            match = re.match(r"^namespace\s+([\w.]+)\s*$", line)
            if match:
                stack.append(("namespace", list(namespace)))
                namespace.extend(match.group(1).split("."))
                continue
            if re.match(r"^(?:noncomputable\s+)?section(?:\s+\w+)?\s*$", line):
                stack.append(("section", list(namespace)))
                continue
            if re.match(r"^end(?:\s+[\w.]+)?\s*$", line):
                if not stack:
                    raise RuntimeError(f"Unbalanced namespace/section in {path}")
                _, namespace = stack.pop()
                continue
            match = re.match(
                r"^(?:@\[[^\n]*\]\s*)?(?:(?:noncomputable|protected)\s+)*"
                r"(theorem|lemma|def|abbrev|instance)\s+([\w']+)", line)
            if match:
                kind, short_name = match.groups()
                declarations_found.append({
                    "name": ".".join(namespace + [short_name]),
                    "kind": kind,
                    "source": str(path.relative_to(ROOT)),
                })
        if any(kind == "namespace" for kind, _ in stack):
            raise RuntimeError(f"Unclosed namespace in {path}")
    names = [item["name"] for item in declarations_found]
    if not names or len(set(names)) != len(names):
        raise RuntimeError("Empty or duplicate public declaration inventory")
    return declarations_found


def check_source(items):
    names = [item["name"] for item in items]
    return (
        "import Exp7Lean.CM.All\n\n"
        "/-! Generated axiom and signature inventory for the actual CM bridge. -/\n\n"
        + "\n".join(f"#print axioms {name}" for name in names)
        + "\n\n"
        + "\n".join(f"#check {name}" for name in names)
        + "\n"
    )


def import_closure(module, visited=None, result=None):
    if visited is None:
        visited, result = set(), []
    if module in visited:
        return result
    visited.add(module)
    path = source_path(module)
    if not path.is_file():
        raise RuntimeError(f"Missing project import: {module}")
    for imported in re.findall(r"^import\s+(Exp7Lean[.\w]*)\s*$", path.read_text(), re.M):
        import_closure(imported, visited, result)
    result.append(module)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=shutil.which("lake"), help="Pinned Lake executable")
    parser.add_argument("--write-checks", action="store_true",
                        help="Regenerate the public declaration inventory")
    args = parser.parse_args()
    items = declarations()
    expected = check_source(items)
    if args.write_checks:
        CHECKS.write_text(expected)
        print(f"Wrote {CHECKS.relative_to(ROOT)} with {len(items)} declaration checks")
        return
    if not args.lake:
        parser.error("lake is not on PATH; supply --lake /absolute/path/to/lake")
    if not CHECKS.is_file() or CHECKS.read_text() != expected:
        raise RuntimeError("Stale inventory; run --write-checks and review the change")

    modules = import_closure(TARGET)
    audited_sources = {item["source"] for item in items}
    closure_sources = {str(source_path(module).relative_to(ROOT)) for module in modules}
    if not audited_sources <= closure_sources:
        raise RuntimeError("An inventoried source is absent from the aggregate import closure")
    for relative_path in audited_sources:
        code = without_comments((ROOT / relative_path).read_text())
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", code):
            raise RuntimeError(f"Prohibited proof escape in {relative_path}")

    paths = [source_path(module) for module in modules]
    paths += [PROJECT / "lean-toolchain", PROJECT / "lake-manifest.json",
              PROJECT / "lakefile.toml", Path(__file__)]
    source_hashes = {str(path.relative_to(ROOT)): sha256(path) for path in paths}
    OUT.mkdir(exist_ok=True)
    receipt = {
        "status": "running",
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "base_head_before_verification": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "scope": "Source-rehashed build, named public declaration axiom audit, and serial "
                 "kernel replay of the complete project import closure for the complex-lattice "
                 "CM bridge, against compiled pinned Mathlib imports. This is not a fresh "
                 "kernel replay of all Mathlib or a terminal BSD theorem.",
        "toolchain": (PROJECT / "lean-toolchain").read_text().strip(),
        "source_sha256": source_hashes,
        "public_declarations": items,
        "public_theorem_count": sum(item["kind"] in {"theorem", "lemma"} for item in items),
        "project_modules_replayed": modules,
        "commands": [],
    }
    environment = os.environ.copy()
    environment["PATH"] = str(Path(args.lake).resolve().parent) + os.pathsep + environment["PATH"]

    def save():
        (OUT / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")

    def run(label, command):
        print(label, flush=True)
        start = time.monotonic()
        log = OUT / f"{label}.log"
        with log.open("w") as stream:
            process = subprocess.run(command, cwd=PROJECT, env=environment, stdout=stream,
                                     stderr=subprocess.STDOUT)
        receipt["commands"].append({
            "label": label, "command": [str(value) for value in command],
            "cwd": "Exp7Lean", "exit_code": process.returncode,
            "elapsed_seconds": round(time.monotonic() - start, 3),
            "log": str(log.relative_to(HERE)), "log_sha256": sha256(log),
        })
        save()
        if process.returncode:
            raise RuntimeError(f"{label} failed; see {log}")
        return log.read_text()

    try:
        receipt["lean_version"] = run("lean-version", [args.lake, "env", "lean", "--version"]).strip()
        if not receipt["lean_version"].startswith("Lean (version 4.37.0-rc1,"):
            raise RuntimeError("Wrong Lean version")
        manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
        mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
        actual_pin = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=PROJECT / ".lake/packages/mathlib", text=True).strip()
        if actual_pin != mathlib["rev"]:
            raise RuntimeError("Mathlib checkout differs from the pinned manifest")
        receipt["mathlib_revision"] = actual_pin
        run("build", [args.lake, "--rehash", "build", TARGET])

        def object_hashes():
            return {
                module: sha256(PROJECT / ".lake/build/lib/lean" /
                               (module.replace(".", "/") + ".olean"))
                for module in modules
            }

        compiled_hashes = object_hashes()
        receipt["module_olean_sha256"] = compiled_hashes
        save()
        output = run("axioms-and-signatures", [args.lake, "env", "lean",
                                             str(CHECKS.relative_to(PROJECT))])
        found = {}
        for name, entries in re.findall(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", output
        ):
            dependencies = {entry.strip() for entry in entries.split(",") if entry.strip()}
            if not dependencies <= ALLOWED_AXIOMS:
                raise RuntimeError(f"Unexpected axioms for {name}: {dependencies}")
            found[name] = sorted(dependencies)
        names = {item["name"] for item in items}
        if set(found) != names:
            raise RuntimeError(f"Axiom inventory mismatch; missing {names - set(found)}, "
                               f"extra {set(found) - names}")
        receipt["declaration_axioms"] = found
        for module in modules:
            run("kernel-" + module, [args.lake, "env", "leanchecker", "-v", module])
        if {str(path.relative_to(ROOT)): sha256(path) for path in paths} != source_hashes:
            raise RuntimeError("A source changed during verification")
        if object_hashes() != compiled_hashes:
            raise RuntimeError("A compiled project object changed during verification")
        receipt["compiled_objects_stable_during_audit_and_replay"] = True
        receipt["status"] = "passed"
        receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save()
        print(f"Passed: {receipt['public_theorem_count']} public theorems, "
              f"{len(items)} audited declarations, {len(modules)} project modules replayed")
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save()
        raise


if __name__ == "__main__":
    main()
