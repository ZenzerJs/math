# Reproducing the rank-nine proof

See the [verification record](audits/independent-review.md) for the completed independent replay and the [targeted release check](audits/independent-review.md#release-recheck) for the 17 corrected memory limits. The instructions below run the entire proof from source.

The [target](lean/src/RankNineCoefficientFinal22.lean) is `ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient`. A complete replay builds 26,803 proof modules and [one literal type check](lean/src/IndependentRankNineLiteral22.lean) from source. The parallel driver then runs [a second check](verification/Check.lean) outside the graph.

## Environment

Use Linux x86-64, Python 3.11 or newer and the official [Lean 4.37.0 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0), commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The checked Linux ZIP has SHA-256 `aba0baaef9b6d0bbf98a512ffc3c00eb0902a1c2ed51abf150a684b6d057f06f`. Use the actual extracted binary, with its matching standard library. The only explicit distribution import is `Std`.

Start with at least 8 GiB of available memory and 8 GiB of free disk. For an eight-worker run, a machine with 16 GiB available to Linux is preferable. The scheduler limits new launches according to free memory and the remaining budgets of active processes. Each Lean process uses one thread. No project objects are distributed, and the build makes no network requests.

## Check the inputs

From the repository root, set the absolute path to the pinned executable. The following example assumes the distribution is under your home directory.

```bash
export LEAN="$HOME/lean-4.37.0-linux/bin/lean"
python3 -B lean/cold_replay.py --lean "$LEAN" --check-only
```

This rehashes the kit, checks the import graph against source and verifies 13,311 compiler and library files. It does not compile the proof. Keep the `lean/` directory unchanged. Additional files there can invalidate the input manifest.

## Build and check the theorem

Choose a fresh directory outside the checkout. The parent must exist. The driver creates the output directory itself and refuses existing outputs.

```bash
export OUT="$(mktemp -d)/rank-nine"
python3 -B verification/replay.py --lean "$LEAN" --output "$OUT" --jobs 8
cat "$OUT/Check.log"
cat "$OUT/PASS.json"
```

Use `--jobs 4` for the default worker limit or `--jobs 1` to serialize all compilations. The [original serial driver](lean/cold_replay.py) is also available for comparison. It uses the same corrected graph and finishes with the in-graph literal check.

```bash
python3 -B lean/cold_replay.py --lean "$LEAN" --output "$(mktemp -d)/serial"
```

Each project compiler invocation uses `--trust=0 -DwarningAsError=true -j1` and the module’s `-M` limit from [GRAPH.json](lean/GRAPH.json). The [17 corrected budgets](audits/memory-caps.csv) are part of the input graph. There is no automatic increase, fallback to prebuilt objects or reuse of earlier attempts.

## Inspect the result

The parallel run must exit successfully and produce `PASS.json`. The literal type is

```lean
∀ (H : Hypergraph) (t : Nat), H.Valid → H.Tau t → 10 * t ≤ H.n + H.m
```

The expected output of `#print axioms` on the named theorem is

```text
'ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The parallel driver records admission order in `launches.jsonl`, individual compiler outputs in `logs/`, memory samples in `metrics.jsonl` and accepted receipts in `ledger.jsonl`. Each receipt includes hashes of the source, output, log and direct imports. After the last compilation the driver verifies these hashes and checks parent completion against the monotonic launch times. Timings and completion order vary, so the ledger hash identifies one run.

An interruption or rejection leaves an incomplete output. Preserve that directory for diagnosis. Repeat the command with a new output path. A successful input check or partial ledger cannot establish the theorem.
