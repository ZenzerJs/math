# Open Math Lab

Research in combinatorics with human-readable proofs, Lean formalizations and independent verification records.

[History](history.md) · [Releases](https://github.com/ZenzerJs/math/releases) · [Reproducing the proofs](#reproducing-the-proofs)

## Caro–Yuster component problem

[**Eventual affine periodicity in the Caro–Yuster component problem**](caro-yuster-recurrence/)

Color every edge of a complete $r$-uniform hypergraph with one of $k$ colors. For each color, count its connected components containing an edge. Let $f(n,k,r)$ be the largest possible minimum of these counts on $n$ vertices.

For every fixed $r\ge 2$ and $k\ge r+1$, there are positive integers $P,D$ such that, for all sufficiently large $n$,

$$
f(n+P,k,r)=f(n,k,r)+D.
$$

[Paper (PDF)](caro-yuster-recurrence/preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/paper.pdf) · [Proof map](caro-yuster-recurrence/CONTENTS.md) · [Verification](caro-yuster-recurrence/audits/independent-review.md) · [Download v1.0.0](https://github.com/ZenzerJs/math/releases/tag/caro-yuster-v1.0.0)

## Shan’s transversal problem

[**The symmetric transversal coefficient at uniformity nine**](shan-transversal-r9/)

A transversal meets every edge. If each edge of a finite hypergraph $H$ contains nine vertices and each pair of distinct edges meets in exactly one vertex, the smallest transversal satisfies

$$
10\,\tau(H)\le |V(H)|+|E(H)|.
$$

A single edge on nine vertices gives equality.

[Proof overview (PDF)](shan-transversal-r9/preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/paper.pdf) · [Proof map](shan-transversal-r9/CONTENTS.md) · [Verification](shan-transversal-r9/audits/independent-review.md) · [Original v1.0.0 release](https://github.com/ZenzerJs/shan-transversal-r9/releases/tag/v1.0.0)

## Thirteen-color spanning-tree discrepancy

[**The exact thirteen-color spanning-tree optimum**](thirteen-color-spanning-trees/)

Color the edges of $K_n$ with thirteen available colors. Let $T_{13}(n)$ be the minimum, over colorings, of the maximum number of edges of one color in a spanning tree. For $n=13h+s\ge3$, $0\le s<13$,

$$
T_{13}(n)=4h-1+\mathbf{1}_{s\ge1}+\mathbf{1}_{s\ge3}+\mathbf{1}_{s\ge6}+\mathbf{1}_{s\ge10}.
$$

The two-vertex value is 1. This exact all-order formula yields a strict gap to the finite clique-cover upper bound at $n=13h+2$ for $h\ge2$, using the published ordinary covering result of Greig, Li and van Rees.

[Readable proof](thirteen-color-spanning-trees/proof/PROOF.md) · [Lean source](thirteen-color-spanning-trees/lean/) · [Verification and prior work](thirteen-color-spanning-trees/audits/independent-review.md)

## Reproducing the proofs

Start in the folder of the result you want to check. All three projects use Lean 4.37.0 and report only `propext`, `Classical.choice` and `Quot.sound`.

| Project | What to run | Compiler output |
| --- | --- | --- |
| Caro–Yuster | [One proof file and four statement checks](caro-yuster-recurrence/LEAN_VERIFICATION.md) | [Declarations and axioms](caro-yuster-recurrence/audits/Check.txt) |
| Shan, rank nine | [26,804 modules with guarded memory limits](shan-transversal-r9/LEAN_VERIFICATION.md) | [Theorem and axioms](shan-transversal-r9/audits/theorem-output.txt) |
| Thirteen-color spanning trees | [62 modules from source](thirteen-color-spanning-trees/LEAN_VERIFICATION.md) | [Independent cold replay](thirteen-color-spanning-trees/audits/independent-cold-replay.txt) |

Open Math Lab developed these proofs with AI assistance. The verification records describe what Lean checked. Questions of priority and publication status are separate.

The Caro–Yuster [code license](caro-yuster-recurrence/LICENSE) and [manuscript license](caro-yuster-recurrence/preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/LICENSE.txt) apply only to that project.
