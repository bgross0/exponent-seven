#!/usr/bin/env python3
"""Compile explicit modules and audit their named theorem dependencies; no default build."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

MATHLIB = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
LEAN_COMMIT = "0b77e12952ad39077d80d8bd6b66d601f225c321"
TAUCETI = "9c71c7c294aaa1e38f3bc7488efb6a291e62d0cd"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, cwd, log, timeout=1200):
    with log.open("w", encoding="utf-8") as output:
        output.write("COMMAND: " + json.dumps(command) + "\n")
        output.flush()
        try:
            p = subprocess.run(command, cwd=cwd, stdout=output,
                               stderr=subprocess.STDOUT, timeout=timeout)
            code = p.returncode
        except subprocess.TimeoutExpired:
            output.write("\nTIMEOUT\n")
            code = 124
    if code:
        print(log.read_text(errors="replace")[-14000:], flush=True)
    return code


def output(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True,
                                   stderr=subprocess.STDOUT, timeout=60).strip()


def axioms(text, theorem):
    escaped = re.escape(theorem)
    if re.search(rf"'{escaped}' does not depend on any axioms", text):
        return []
    match = re.search(rf"'{escaped}' depends on axioms: \[(.*?)\]", text, re.S)
    if not match:
        raise RuntimeError("Missing axiom report for " + theorem)
    found = sorted({x.strip() for x in match.group(1).replace("\n", " ").split(",")
                    if x.strip()})
    if set(found) - ALLOWED:
        raise RuntimeError(f"{theorem}: forbidden axioms {sorted(set(found) - ALLOWED)}")
    return found


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project", type=Path, required=True)
    p.add_argument("--targets", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    project, targets, out = args.project.resolve(), args.targets.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    receipt = {
        "accepted": False, "candidate_commit": os.environ.get("GITHUB_SHA"),
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "mathlib_commit": MATHLIB, "lean_commit": LEAN_COMMIT,
        "verification": "Lean compilation plus transitive axiom audit; no independent leanchecker replay",
        "allowed_axioms": sorted(ALLOWED), "modules": [],
    }
    try:
        spec = json.loads(targets.read_text())
        if not spec["modules"]:
            raise RuntimeError("Empty target list")
        if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.0-rc1":
            raise RuntimeError("Wrong lean-toolchain")
        version = output(["lake", "env", "lean", "--version"], project)
        if "version 4.37.0-rc1" not in version or LEAN_COMMIT[:12] not in version:
            raise RuntimeError("Wrong compiler: " + version)
        receipt["compiler"] = version
        manifest = json.loads((project / "lake-manifest.json").read_text())
        packages = {p["name"]: p for p in manifest["packages"]}
        if packages["mathlib"]["rev"] != MATHLIB:
            raise RuntimeError("Mathlib manifest pin changed")
        if output(["git", "rev-parse", "HEAD"], project / ".lake/packages/mathlib") != MATHLIB:
            raise RuntimeError("Mathlib checkout pin changed")
        if spec.get("requires_tauceti"):
            if packages["TauCeti"]["rev"] != TAUCETI:
                raise RuntimeError("TauCeti manifest pin changed")
            if output(["git", "rev-parse", "HEAD"], project / ".lake/packages/TauCeti") != TAUCETI:
                raise RuntimeError("TauCeti checkout pin changed")
            receipt["tauceti_commit"] = TAUCETI
        receipt["targets_sha256"] = sha(targets)
        receipt["lakefile_sha256"] = sha(project / "lakefile.toml")
        receipt["manifest_sha256"] = sha(project / "lake-manifest.json")
        for target in spec["modules"]:
            module, declarations = target["module"], target["declarations"]
            record = {"module": module, "accepted": False}
            receipt["modules"].append(record)
            try:
                if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", module) or not declarations:
                    raise RuntimeError("Invalid/empty target specification")
                source = project / (module.replace(".", "/") + ".lean")
                record["source_sha256"] = sha(source)
                print("BUILD " + module, flush=True)
                if run(["lake", "--rehash", "build", module], project,
                       out / (module + ".build.log")):
                    raise RuntimeError("Module build failed; see its build log")
                audit = project / ("Audit_" + module.replace(".", "_") + ".lean")
                audit.write_text("import " + module + "\n\n" + "\n".join(
                    f"#check @{name}\n#print axioms {name}" for name in declarations
                ) + "\n", encoding="utf-8")
                record["audit_sha256"] = sha(audit)
                audit_log = out / (module + ".axioms.log")
                if run(["lake", "env", "lean", str(audit)], project, audit_log, timeout=600):
                    raise RuntimeError("Signature/axiom audit did not compile")
                text = audit_log.read_text(errors="replace")
                record["declarations"] = {name: axioms(text, name) for name in declarations}
                if sha(source) != record["source_sha256"]:
                    raise RuntimeError("Candidate source changed during verification")
                record["olean_sha256"] = sha(project / ".lake/build/lib/lean" /
                    (module.replace(".", "/") + ".olean"))
                record["accepted"] = True
            except Exception as error:
                record["error"] = str(error)
            print(module + ": " + ("ACCEPTED" if record["accepted"] else "FAILED — " +
                                  record.get("error", "")), flush=True)
            (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        receipt["accepted"] = all(x["accepted"] for x in receipt["modules"])
    except Exception as error:
        receipt["error"] = str(error)
        print("SETUP FAILED: " + str(error), file=sys.stderr, flush=True)
    finally:
        receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return 0 if receipt["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

