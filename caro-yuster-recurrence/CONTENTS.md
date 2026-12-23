# Contents

## Combinatorics

### Family 1

*Eventual affine periodicity in the Caro–Yuster component problem* · December 17, 2026

[Manuscript](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/paper.pdf) · [LaTeX source](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/paper.tex) · [Related work](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/README.md#related-work) · [History](history.md)

Theorem 1 bounds the error in the linear approximation. Theorem 2 proves the general exact recurrence and identifies its slope. Sections 4–6 explain why the increment eventually agrees across all sufficiently large orders.

### Lean proof

| Paper | Main idea | Lean source |
|---|---|---|
| §1 | Components, the extremal functions and the rational cut | [Definitions](lean/CaroYusterExact.lean#L473-L506) |
| §2 | Preserve a common component label for each edge | [Representatives](lean/CaroYusterExact.lean#L75) · [Bounded core](lean/CaroYusterExact.lean#L129) |
| §3 | Create isolated components with a grid | [Grid](lean/CaroYusterExact.lean#L736) · [Bounded error](lean/CaroYusterExact.lean#L1047) |
| §4 | Preserve old components during extension | [Proxy coloring](lean/CaroYusterExact.lean#L1071) · [Construction](lean/CaroYusterExact.lean#L1209) · [Increment](lean/CaroYusterExact.lean#L1410) |
| §5 | Bound indecomposable plans and choose a common step | [Dickson’s lemma](lean/CaroYusterExact.lean#L1550) · [Atom bound](lean/CaroYusterExact.lean#L1871) · [Uniform step](lean/CaroYusterExact.lean#L2060) |
| §6 | Stabilize each residue class | [Integer argument](lean/CaroYusterExact.lean#L1704) · [Periodicity](lean/CaroYusterExact.lean#L2103) |
| §6 | Identify the rational slope | [Slope](lean/CaroYusterExact.lean#L2165) · [Combined theorem](lean/CaroYusterExact.lean#L2188) |
| §7 | Check the four statements | [Type checks](verification/Check.lean) · [Axiom output](audits/Check.txt) |

[Replay instructions](LEAN_VERIFICATION.md) · [Verification record](audits/independent-review.md) · [Machine-readable summary](audits/PASS.json)
