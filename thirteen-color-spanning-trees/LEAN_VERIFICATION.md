# Lean verification

## Reproduce from source

Requires Lean **4.37.0**, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, and Bash. Only Lean core and Std are required; no Mathlib or other external mathematical premise is needed.

From this directory (replace the example path with the actual pinned Lean executable, not an elan shim):

```bash
cd lean
sha256sum -c SHA256SUMS
LEAN=/absolute/path/to/lean-4.37.0/bin/lean bash replay.sh | tee replay-output.txt
```

The supplied script creates a fresh temporary directory, copies the 62 local sources and checks each module in topological order with `--trust=0 -DwarningAsError=true -j1 -M1700`. It prints `SOURCE-ONLY REPLAY PASS` only after all modules succeed. A clean environment with at least 2 GiB of available memory is recommended.

## The exact endpoints

`AllOrderUnconditional.literal_exact_thirteen` states both directions: every symmetric 13-coloring admits a graph spanning tree and color attaining at least the formula, and there is a symmetric 13-coloring bounding every graph spanning tree and color by the formula. The graph-tree predicate uses symmetry, irreflexivity, connectedness and absence of simple cycles. It counts unordered edges without duplication.

The four endpoints are `exact_thirteen`, `exact_thirteen_two`, `exact_formula`, and `literal_exact_thirteen`. The strict cold replay reported exactly `propext`, `Classical.choice`, and `Quot.sound` for each. No `sorry`, `admit`, custom axioms, or `native_decide` are used in the supplied proof modules.

The 62 Lean source files, module order and replay script are byte-identical to those used by the independent December 24 cold replay. Their digests are listed in [lean/SHA256SUMS](lean/SHA256SUMS). See [the unedited successful compiler log](audits/independent-cold-replay.txt).
