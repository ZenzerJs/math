#!/usr/bin/env python3
"""Guarded, dependency-ordered cold replay for the rank-nine Lean proof."""
import argparse
import collections
import hashlib
import heapq
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parents[1]
KIT = ROOT / "lean"
SRC = KIT / "src"
TARGET = "ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(rb"sorryAx|Lean\.trustCompiler|Lean\.ofReduceBool|warning:|error:")
MIB = 1024**2


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def available():
    text = Path("/proc/meminfo").read_text()
    return int(re.search(r"MemAvailable:\s*(\d+)", text)[1]) // 1024


def rss(proc):
    try:
        status = Path(f"/proc/{proc.pid}/status").read_text()
        match = re.search(r"VmRSS:\s*(\d+)", status)
        return int(match[1]) // 1024 if match else 0
    except (FileNotFoundError, ProcessLookupError):
        return 0


def append(path, data):
    with path.open("a") as f:
        print(json.dumps(data, sort_keys=True), file=f)


def check_log(path, final=False):
    data = path.read_bytes()
    require(not BAD.search(data), f"Rejected diagnostic in {path.name}")
    groups = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data.decode())
    reports = [(name, {x.strip() for x in names.split(",") if x.strip()})
               for name, names in groups]
    require(all(a <= ALLOWED for _, a in reports), f"Unexpected axiom in {path.name}")
    if final:
        require(reports == [(TARGET, ALLOWED)], f"Unexpected final report in {path.name}")


def flags(cap):
    return ["-j1", f"-M{cap}", "--trust=0", "-DwarningAsError=true"]


def stop(proc):
    if proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=6)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()


def build(lean, out, jobs):
    start = time.monotonic()
    with (out / "check.log").open("xb") as log:
        subprocess.run([sys.executable, "-B", "cold_replay.py", "--lean", str(lean),
                        "--check-only"], cwd=KIT, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    print((out / "check.log").read_text(), flush=True)
    graph = json.loads((KIT / "GRAPH.json").read_text())
    order = (KIT / "ORDER.txt").read_text().splitlines()
    info = json.loads((KIT / "REPLAY.json").read_text())
    require(info["name"] == TARGET and len(graph) == 26804, "Wrong closure")
    objects, logs, home = (out / p for p in ("obj", "logs", "home"))
    for p in (objects, logs, home):
        p.mkdir()
    env = {"HOME": str(home), "LEAN_PATH": str(objects), "LC_ALL": "C", "TZ": "UTC",
           "PATH": str(lean.parent) + ":/usr/bin:/bin"}
    children = collections.defaultdict(list)
    height = {}
    for name in reversed(order):
        height[name] = 1 + max((height[x] for x in children[name]), default=0)
        for parent in graph[name]["imports"]:
            children[parent].append(name)
    pending = {k: len(v["imports"]) for k, v in graph.items()}
    priority = {n: (-height[n], i, n) for i, n in enumerate(order)}
    ready = [priority[n] for n in order if not pending[n]]
    heapq.heapify(ready)
    active, accepted = {}, {}
    ledger = out / "ledger.jsonl"
    last_sample = -10
    low = available()
    peak = 0
    idle_since = None

    def guard():
        mem = available()
        require(mem >= 1536 and shutil.disk_usage(out).free >= 512*MIB,
                "Emergency memory or disk floor")
        return mem

    try:
        while active or ready:
            mem = guard()
            low = min(low, mem)
            for n, (proc, row) in list(active.items()):
                if proc.poll() is None:
                    continue
                del active[n]
                log = logs / (n + ".log")
                tmp = objects / (n + ".olean.partial")
                obj = objects / (n + ".olean")
                row.update(exit=proc.returncode, log=digest(log),
                           finish_s=time.monotonic() - start)
                try:
                    require(proc.returncode == 0 and tmp.is_file(), "Compiler failed: " + n)
                    check_log(log, n in {info["root"], "RankNineCoefficientFinal22"})
                except Exception:
                    append(out / "rejected.jsonl", row)
                    raise
                tmp.rename(obj)
                row["object"] = digest(obj)
                append(ledger, row)
                accepted[n] = row["object"]
                for child in children[n]:
                    pending[child] -= 1
                    if pending[child] == 0:
                        heapq.heappush(ready, priority[child])
                if len(accepted) % 100 == 0 or n == info["root"]:
                    print(len(accepted), n, round(time.monotonic()-start, 1), flush=True)

            while ready and len(active) < jobs:
                n = ready[0][2]
                cap = graph[n]["memory_mib"]
                require(100 <= cap <= 4400, "Invalid memory limit")
                reserve = sum(max(0, graph[k]["memory_mib"] - rss(p))
                              for k, (p, _) in active.items())
                if available() < max(5120, reserve + cap + 4352):
                    break
                require(shutil.disk_usage(out).free >= 1024*MIB, "Insufficient disk")
                heapq.heappop(ready)
                src = SRC / (n + ".lean")
                require(digest(src) == graph[n]["source"], "Changed source: " + n)
                parents = {p: accepted[p] for p in graph[n]["imports"]}
                for p, h in parents.items():
                    require(digest(objects / (p + ".olean")) == h, "Changed parent: " + p)
                row = dict(module=n, parents=parents, flags=flags(cap), source=graph[n]["source"],
                           start_s=time.monotonic()-start, prior_acceptances=len(accepted))
                tmp = objects / (n + ".olean.partial")
                cmd = [str(lean), *row["flags"], "-o", str(tmp), src.name]
                with (logs / (n + ".log")).open("xb") as log:
                    proc = subprocess.Popen(cmd, cwd=SRC, env=env, stdout=log,
                                            stderr=subprocess.STDOUT)
                active[n] = (proc, row)
                peak = max(peak, len(active))
                append(out / "launches.jsonl", row)

            now = time.monotonic()
            if now - start - last_sample >= 10:
                last_sample = now - start
                append(out / "metrics.jsonl", dict(elapsed_s=last_sample, available_mib=mem,
                       accepted=len(accepted), active=list(active), ready=len(ready)))
            if ready and not active:
                idle_since = idle_since or now
                require(now-idle_since < 180, "Insufficient available memory")
            else:
                idle_since = None
            time.sleep(0.05 if active else 0.5)
    finally:
        for proc, _ in active.values():
            stop(proc)

    require(set(accepted) == set(graph), "Incomplete closure")
    checked, finishes, positions = {}, {}, {}
    for line in ledger.read_text().splitlines():
        row = json.loads(line)
        n = row["module"]
        spec = graph[n]
        require(n not in checked and row["exit"] == 0, "Duplicate or failed module")
        require(row["flags"] == flags(spec["memory_mib"]), "Wrong flags")
        require(row["source"] == spec["source"] == digest(SRC / (n+".lean")), "Source hash")
        require(row["parents"] == {p: checked[p] for p in spec["imports"]}, "Parent hash")
        require(all(finishes[p] <= row["start_s"] and positions[p] <= row["prior_acceptances"]
                    for p in spec["imports"]), "Parent order")
        require(row["object"] == digest(objects / (n+".olean")), "Object hash")
        require(row["log"] == digest(logs / (n+".log")), "Log hash")
        checked[n] = row["object"]
        positions[n] = len(checked)
        finishes[n] = row["finish_s"]
    require(checked == accepted, "Ledger mismatch")
    require(available() >= 5802, "Insufficient memory for literal check")
    probe = ROOT / "verification" / "Check.lean"
    result = out / "Check.log"
    with result.open("xb") as log:
        proc = subprocess.Popen([str(lean), *flags(1450), probe.name], cwd=probe.parent,
                                env=env, stdout=log, stderr=subprocess.STDOUT)
        try:
            while proc.poll() is None:
                guard()
                time.sleep(0.15)
            require(proc.returncode == 0, "Literal check failed")
        finally:
            stop(proc)
    check_log(result, True)
    summary = dict(state="PASS", theorem=TARGET, modules=len(checked),
                   imports=sum(len(g["imports"]) for g in graph.values()),
                   compiler=info["version"], jobs=jobs, max_active=peak,
                   elapsed_seconds=round(time.monotonic()-start, 3),
                   minimum_available_mib=low, graph=digest(KIT/"GRAPH.json"),
                   source_manifest=digest(KIT/"SHA256SUMS"), ledger=digest(ledger),
                   verifier=digest(Path(__file__)), probe=digest(probe),
                   probe_output=digest(result), literal=result.read_text())
    (out / "PASS.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False)+"\n")
    print(result.read_text(), "PASS", len(checked), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 9))
    args = parser.parse_args()
    out = args.output.resolve()
    require(sys.platform == "linux" and sys.version_info >= (3, 11), "Linux and Python 3.11+")
    require(not out.exists() and out != ROOT and ROOT not in out.parents,
            "Use a new output directory outside this checkout")
    require(available() >= 8192 and shutil.disk_usage(out.parent).free >= 8192*MIB,
            "Start with 8 GiB free memory and disk")
    out.mkdir(mode=0o700)
    try:
        build(args.lean.resolve(), out, args.jobs)
    except BaseException:
        (out / "NOT-COMPLETE.txt").write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    main()
