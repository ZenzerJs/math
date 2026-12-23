# Reproducing the Caro–Yuster recurrence

The proof is a [single Lean file](lean/CaroYusterExact.lean) importing only `Std`. No Mathlib checkout, project cache or generated certificate is required. The [statement checks](verification/Check.lean) test four declarations independently of the prose description.

## Run the complete check

Use Python 3.11 or newer and the official [Lean 4.37.0 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0), commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The recorded run used Linux x86-64. From the directory containing this guide, point the verifier at the installed compiler binary. With the pinned toolchain installed through elan, use

```bash
export LEAN="$(elan which lean)"
export OUT="$(mktemp -d)/caro-yuster"
python3 -B verification/replay.py --lean "$LEAN" --output "$OUT"
cat "$OUT/PASS.json"
```

For a manually extracted distribution, set `LEAN` to its absolute `bin/lean` path instead. Use a new output path outside this checkout. The verifier creates it and refuses to overwrite earlier results.

The verifier checks the compiler revision and [source manifest](lean/SHA256SUMS), copies both Lean files into the fresh directory, and runs the [static audit](lean/scripts/audit_axioms.py). It then compiles the proof and checks the four explicit statements against the newly built object with

```text
--trust=0 -DwarningAsError=true -j1 -M2200
```

It checks both transcripts for forbidden diagnostics, missing principal declarations and unexpected axioms. A complete run ends with `PASS.json`. The [recorded run](audits/PASS.json) gives hashes for each input and transcript. Timings vary by host.

## Run the original standalone proof

For a shorter check with Lean 4.37.0 on the path, run

```bash
cd lean
sha256sum -c SHA256SUMS
sh replay.sh
```

This checks the original source and prints axiom dependencies. The complete check also verifies a separate file containing literal statements and checks the transcripts programmatically.

## What the declarations establish

| Declaration in `CaroYuster` | Scope |
|---|---|
| `bounded_error` | Two-sided additive error and a bound on the support density |
| `periodicity` | Existence of a positive period and increment beyond some threshold |
| `exact_slope` | Identification of the slope given an eventual recurrence |
| `periodicity_with_slope` | Recurrence and slope together from $r\ge2$ and $k\ge r+1$ alone |

The Lean predicate `z k r a b` says $b>0$ and $am\le bq(m,k,r)$ for every $m\ge r$. It expresses $a/b\le z_{k,r}$ without using a real-number library. The combined theorem proves that this holds exactly when $b>0$ and $aP\le b(P-rD)$. Since $rD\le P$, the natural-number subtraction agrees with ordinary subtraction.

[Full compiler output](audits/CaroYusterExact.txt) · [Explicit statements and axioms](audits/Check.txt) · [Verification record](audits/independent-review.md)
