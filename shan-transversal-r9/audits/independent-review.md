# Independent review of the rank-nine theorem

December 22, 2026 · **Full independent replay passed** · [Run summary](full-replay.json) · [Theorem and axiom output](theorem-output.txt)

The first independent replay built 26,804 source modules and checked 56,652 direct project imports with Lean 4.37.0. The source-only kit contained 26,803 proof modules and a literal type check. The original integration graph counted two different audit probes, explaining its total of 26,805.

## Scope

The [definitions](../lean/src/B51Four5444PinIntegrated.lean#L161-L184) use duplicate-free lists. Two different orderings of the same edge would intersect in nine points, violating the required intersection size of one. Numbering the vertices of a finite hypergraph and enumerating its edges preserves incidences and transversal size. The ground set can include isolated vertices. An empty edge family has minimum cover size zero.

The [check](../verification/Check.lean) applies the original declaration to the explicit type with only validity and minimum transversal size as hypotheses. The [named theorem](../lean/src/RankNineCoefficientFinal22.lean) reported precisely `propext`, `Classical.choice` and `Quot.sound`. There was no remaining certificate, matching or degree assumption. The full replay provides the evidence for this theorem-level result.

## Main mathematical concern

A finite search can establish the required physical exclusion only if the proof takes every candidate into a checked search domain. In the $(24,2,7)$ case a weaker domain admitted a configuration. The [repair](../lean/src/Fano2427Repair.lean) dispatches 32 ordinary cases and three strengthened ones. The [remaining groups](../lean/src/Fano2427RestrictedJoin.lean) and the [two final](../lean/src/FinalActualR36.lean) [physical exclusions](../lean/src/FinalActualR37.lean) enter the compiled proof. The independent check confirmed the resulting theorem has no search assumptions.

## Recovery and provenance

The original replay began serially, then used a dependency scheduler with up to eight workers. After an interruption the reviewer rechecked completed receipts and rebuilt eight unfinished modules. Seventeen modules hit their 1,450 MiB limit. Eight passed at 2,100 MiB and nine at 2,200 MiB with identical source and parent hashes. The staged run took approximately 1 h 57 min including recovery. The clock jumped backward during the run. Scheduler event counts and parent receipts resolved the two apparent parent-child timestamp inversions.

The [release graph](../lean/GRAPH.json) incorporates those [17 changes](memory-caps.csv) in advance. Every Lean source and every direct import is unchanged. The commit and source manifest in the full replay summary identify the original proof and source kit. The release has a separate manifest because its memory settings and packaging changed.

| Original artifact | SHA-256 |
|---|---|
| Source archive | `8920d15cd9d204f4b3afadb99f3890115deb3cb54e198d0f5764d57c7fefd83e` |
| Original dependency graph | `dac124c67aba06fa1a51a864bf6e9541effd010acbd11493793a72c7cef688e6` |
| Independent ledger | `a14d85d4e42f247073f92396657335b86678c96c59ea0113f35b5c41581ea205` |

## Release recheck

December 23, 2026 (UTC) · **17 of 17 passed** · [Run summary](recheck.json) · [Per-module results](recheck.csv)

The separate full build of the release checkout stopped intentionally after 3,741 of 26,804 modules had passed, with zero rejections. It did not reach the final theorem. The follow-up check tested the corrected budgets on the [release sources](https://github.com/ZenzerJs/shan-transversal-r9/commit/0ed0abb92535e1a96e128506fe8098ae61976c4f).

The reviewer verified 471 supporting objects against the earlier independent ledger, then compiled the 17 targets from source in a fresh directory, one at a time. No target object was reused. Each compilation used Lean 4.37.0 with `--trust=0 -DwarningAsError=true -j1` and its release memory limit.

| Modules | Count | Limit per process | Result |
|---|---:|---:|---|
| DenseFive2535 leaves | 8 | 2,100 MiB | 8 passed |
| DenseFive2536 leaves | 6 | 2,200 MiB | 6 passed |
| M2424M24 suffixes 16, 23 and 36 | 3 | 2,200 MiB | 3 passed |

All 17 compiled objects and all 17 compiler logs had the same SHA-256 hashes as the corresponding successful outputs of the full independent replay. The targeted check took 119.46 seconds including validation. Peak sampled process memory was 2,033 MiB.

The result covers uniformity nine. The [literature notes](../preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/README.md#related-work) give context on adjacent work and earlier examples. This review makes no claim of priority or peer review.
