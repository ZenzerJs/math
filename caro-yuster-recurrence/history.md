# History

## December 23, 2026

**[Release v1.0.0](https://github.com/ZenzerJs/math/releases/tag/caro-yuster-v1.0.0)**

The revised paper clarifies unused colors and repeated owners in the extension. A [separate standalone replay](audits/independent-review.md#standalone-replay) produced the same source transcript as the full check.

## December 22, 2026

**Verification Update**

*Eventual affine periodicity in the Caro–Yuster component problem* ([family 1](CONTENTS.md#family-1)). A fresh Lean 4.37.0 build checked the four main declarations against explicit statements. The combined theorem derives the recurrence and the rational slope from the parameter bounds alone.

- [Verification record](audits/independent-review.md)
- [Theorem statements and axiom output](audits/Check.txt)

## December 17, 2026

**Manuscript**

*Eventual affine periodicity in the Caro–Yuster component problem* ([family 1](CONTENTS.md#family-1)). For every fixed uniformity $r\ge 2$ and number of colors $k\ge r+1$, the optimum satisfies $f(n+P,k,r)=f(n,k,r)+D$ for all sufficiently large $n$. The paper gives a component-preserving extension and identifies the slope $D/P$.

- [Manuscript (PDF)](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/paper.pdf)
- [Formal proof](lean/CaroYusterExact.lean)
- [Version notes and related work](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/README.md)
