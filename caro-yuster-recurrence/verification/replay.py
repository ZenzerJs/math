#!/usr/bin/env python3
"""Fresh Lean build and statement checks for the Caro–Yuster recurrence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
FLAGS = ["--trust=0", "-DwarningAsError=true", "-j1", "-M2200"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {"CaroYuster." + name for name in (
    "bounded_error", "periodicity", "exact_slope", "periodicity_with_slope"
)}


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def reports(path):
    text = path.read_text(encoding="utf-8")
    require(not re.search(r"sorryAx|Lean\.trustCompiler|Lean\.ofReduceBool|warning:|error:", text),
            "Unexpected diagnostics in " + path.name)
    pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require(len(pairs) == text.count("depends on axioms:"), "Unparsed axiom report")
    found = {}
    for name, raw in pairs:
        axioms = {x.strip() for x in raw.split(",") if x.strip()}
        require(axioms <= ALLOWED, "Unexpected axiom for " + name)
        if name in NAMES:
            require(axioms == ALLOWED, "Changed axiom set for " + name)
            found[name] = sorted(axioms)
    require(set(found) == NAMES, "Missing principal declarations in " + path.name)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True, help="Actual Lean binary")
    parser.add_argument("--output", type=Path, required=True, help="New directory outside checkout")
    args = parser.parse_args()
    out, lean = args.output.resolve(), args.lean.resolve()
    require(lean.is_file(), "Pass an installed Lean 4.37.0 binary")
    require(not out.exists() and out != ROOT and ROOT not in out.parents,
            "Choose an absent directory outside the repository")
    out.mkdir(mode=0o700)
    env = {"PATH": str(lean.parent) + os.pathsep + os.defpath,
           "HOME": str(out), "LEAN_PATH": str(out), "LC_ALL": "C", "TZ": "UTC"}
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    require("version 4.37.0," in version and COMMIT in version, "Wrong Lean version or commit")
    for line in (ROOT / "lean/SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        require(sha(ROOT / "lean" / name) == expected, "Wrong source hash for " + name)
    sources = [ROOT / "lean/CaroYusterExact.lean", ROOT / "verification/Check.lean"]
    for p in sources:
        shutil.copyfile(p, out / p.name)
    auditor = ROOT / "lean/scripts/audit_axioms.py"
    audit = [sys.executable, "-B", str(auditor), "--lean-root", str(out)]
    subprocess.run(audit, check=True)
    start = time.monotonic()
    logs = {}
    for p in sources:
        log = out / (p.stem + ".txt")
        cmd = [lean, *FLAGS]
        if p == sources[0]:
            cmd.extend(["-o", "CaroYusterExact.olean"])
        with log.open("xb") as f:
            subprocess.run([*cmd, p.name], cwd=out, env=env, stdout=f,
                           stderr=subprocess.STDOUT, check=True)
        require(sha(out / p.name) == sha(p), "Changed source")
        subprocess.run([*audit, "--axioms-log", str(log)], check=True)
        axioms = reports(log)
        logs[log.name] = sha(log)
    summary = dict(state="PASS", compiler=version, flags=FLAGS,
                   sources={p.name: sha(p) for p in sources}, logs=logs,
                   axioms=axioms, elapsed_seconds=round(time.monotonic()-start, 3))
    (out / "PASS.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print((out / "Check.txt").read_text(encoding="utf-8"))
    print("PASS: all four declarations and explicit statements checked.")


if __name__ == "__main__":
    main()
