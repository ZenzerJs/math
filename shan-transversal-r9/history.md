# History

## December 23, 2026

**Verification Update**

*The symmetric transversal coefficient at uniformity nine* ([family 1](CONTENTS.md#family-1)). The release now includes the memory limits used for 17 modules in the [December 22 replay](#december-22-2026). All 17 compiled on the first attempt with those limits. Their output files and axiom logs matched the full independent replay byte for byte.

- [Verification record and scope](audits/independent-review.md#release-recheck)
- [Per-module results and hashes](audits/recheck.csv)

## December 22, 2026

**New Results Added**

*The symmetric transversal coefficient at uniformity nine* ([family 1](CONTENTS.md#family-1)). Every finite linear intersecting 9-uniform hypergraph has a transversal of size at most one tenth of its total number of vertices and edges. A single edge gives equality. The Lean proof establishes the rank-nine case of [Shan’s Problem 8.3](https://arxiv.org/pdf/2612.20621v1#page=32).

- [The symmetric transversal coefficient at uniformity nine](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/paper.pdf)
- [Lean formalization](lean/src/RankNineCoefficientFinal22.lean)
- [Independent verification and axiom report](audits/independent-review.md)
