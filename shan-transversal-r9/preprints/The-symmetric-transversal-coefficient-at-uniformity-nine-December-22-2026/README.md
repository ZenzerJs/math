# The symmetric transversal coefficient at uniformity nine

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](../../CONTENTS.md#lean-proof) · [Verification](../../LEAN_VERIFICATION.md)

## Version notes

The December 22, 2026 overview is adapted from the Open Math Lab manuscript. It explains the reduction to a fourteen-label matching statement and identifies the formal proofs of the finite exclusions. The complete proof is distributed as Lean source. The overview does not reproduce every enumeration by hand.

To typeset the overview, run `tectonic --untrusted paper.tex` in this directory. The first run may fetch TeX resources. Typesetting is independent of the Lean build.

## Related work

- [Erfang Shan, Problem 8.3](https://arxiv.org/pdf/2612.20621v1#page=32) asks for the coefficient $1/(r+1)$ at general uniformity. See also [§2.3](https://arxiv.org/pdf/2612.20621v1#page=4) for earlier work by [Vázquez-Ávila](https://doi.org/10.1051/ro/2026085) and the [presentation with Becerra Solis](https://www.youtube.com/watch?v=Kc3gFRSGL3U&t=510s).
- [Matthew Fong’s Lean formalization](https://github.com/matthewfongappdev-lgtm/shan-transversal-r8) addresses the adjacent rank-eight case.
- [Alfaro and Vázquez-Ávila, Lemma 3.1 and Theorem 3.1](https://www.dmlett.com/archive/DML20_v3_p61_66.pdf#page=3) concern the restricted case $\tau=r$. The maximum-degree conclusion $\Delta=r$ of the supporting lemma fails in general. [János Barát’s 2020 example](https://arxiv.org/pdf/2011.04444#page=12) already gives a witness with $r=\tau=6$ and $\Delta=5$. This gap does not disprove the transversal inequality. The formalization here does not assume the degree conclusion.

This repository makes no historical priority claim. When referring to the formalization, please include the repository URL and the revision you checked.
