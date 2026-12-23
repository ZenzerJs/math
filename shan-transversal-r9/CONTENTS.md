# Contents

## Combinatorics

### Family 1

*The symmetric transversal coefficient at uniformity nine* · December 22, 2026

[Proof overview](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/paper.pdf) · [LaTeX source](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/paper.tex) · [Version notes and references](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/README.md) · [History](history.md#december-22-2026)

The theorem gives the sharp symmetric bound on the minimum size of a transversal for linear intersecting 9-uniform hypergraphs.

### Lean proof

The formalization is split across 26,803 proof modules. The following entry points trace the argument without requiring a directory listing of all generated cases.

| Part of the argument | Entry point |
|---|---|
| Vertices, edges, covers and minimum size | [Hypergraph definitions](lean/src/B51Four5444PinIntegrated.lean#L161-L184) |
| Arithmetic reduction to four cases | [Reduction to the last case](lean/src/B51Four5444PinIntegrated.lean#L13214-L13245) |
| Four-star obstruction | [Original hypergraph](lean/src/FourQuadOriginalComplete.lean) |
| Matching on fourteen labels | [Exact matching statement](lean/src/B51Four5444PinIntegrated.lean#L8428-L8431) |
| Counting disjoint triples | [Signed moment identity](lean/src/Dense14ActualMomentReplay.lean) |
| Pasch and Fano configurations | [Geometric reduction](lean/src/Dense14CapActualSix.lean) · [Exceptional case](lean/src/Fano2427Repair.lean) |
| Fifteen normalized cases with five residual triples | [Complete exclusion](lean/src/ShanDenseFiveAllClosed.lean) |
| Eighteen historical cases | [Reduction](lean/src/Historical18Split22.lean) · [Last two inputs](lean/src/Old12FromFinalTwo22.lean) |
| Final physical exclusions | [Case (24,3,6)](lean/src/FinalActualR36.lean) · [Case (24,3,7)](lean/src/FinalActualR37.lean) |
| Unconditional theorem | [Definitions](lean/src/R9LinkVocabulary22.lean) · [Assembly](lean/src/RankNineCoefficientFinal22.lean) |
| Explicit statement and axioms | [Module 26,804](lean/src/IndependentRankNineLiteral22.lean) · [Post-build check](verification/Check.lean) |

[Build instructions](LEAN_VERIFICATION.md) · [Dependency graph](lean/GRAPH.json) · [Topological order](lean/ORDER.txt) · [Source hashes](lean/SHA256SUMS)
