# The exact thirteen-color spanning-tree optimum

For an edge coloring of the complete graph $K_n$ with thirteen available colors, consider the largest number of edges of a single color that can occur in a spanning tree. Let $T_{13}(n)$ be the minimum of this number over all colorings.

**Theorem.** $T_{13}(2)=1$. For $n\ge3$, write $n=13h+s$, $0\le s<13$. Then

$$
T_{13}(n)=4h-1+\mathbf{1}_{s\ge1}+\mathbf{1}_{s\ge3}+\mathbf{1}_{s\ge6}+\mathbf{1}_{s\ge10}.
$$

The five plateaus for residues 0, 1–2, 3–5, 6–9, 10–12 are $4h-1,4h,4h+1,4h+2,4h+3$.

The result is unconditional in Lean 4.37.0, using the ordinary graph-theoretic definition of a spanning tree. The only mathematical hypothesis is $n\ge2$. Colorings need not use every available color.

## Why it matters

Gishboliner, Krivelevich and Michaeli established the leading asymptotic coefficient $4/13$ and asked whether their finite clique-cover upper bound is always tight. The exact formula above, together with the published ordinary covering result of Greig, Li and van Rees, gives a strict gap at every $n=13h+2$, $h\ge2$: the graph optimum is $4h$, whereas the clique-cover upper bound is $4h+1$. At $n=28$, the values are 8 and 9.

The graph formula is proved in Lean without an external covering theorem as a premise. The finite-bound comparison uses the published covering result; it is not presented as a separate Lean theorem. The asymptotic coefficient and projective-plane constructions are established prior work. No historical-priority or journal-acceptance claim is made.

## Proof and reproducibility

- [Readable proof](proof/PROOF.md), including the [third-jump argument](proof/third-jump-all-h.md) and [weighted second-jump argument](proof/second-jump-weighted.md).
- [Exact formal statement](lean/AllOrderUnconditional.lean) and [complete Lean source](lean/).
- [Reproduction instructions](LEAN_VERIFICATION.md) and [independent cold replay](audits/independent-cold-replay.txt) (62/62 modules; only standard axioms).
- [Verification and prior-work notes](audits/independent-review.md).

The proof was developed with AI assistance as part of Open Math Lab. Formal verification and historical priority are separate.
