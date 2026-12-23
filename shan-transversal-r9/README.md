# The symmetric transversal coefficient at uniformity nine

**[Proof overview (PDF)](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/paper.pdf)** · [Download v1.0.0](https://github.com/ZenzerJs/shan-transversal-r9/releases/tag/v1.0.0) · [Verify with Lean](LEAN_VERIFICATION.md)

A *transversal* is a set of vertices that meets every edge. This proof settles the rank-nine case of [Shan’s Problem 8.3](https://arxiv.org/pdf/2612.20621v1#page=32). Earlier work on the same coefficient problem is listed under [Related work](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/README.md#related-work).

**Theorem.** Let $H$ be a finite hypergraph in which every edge contains nine vertices and every two distinct edges share exactly one vertex. Its minimum transversal size satisfies

$$
\tau(H) \le \frac{|V(H)| + |E(H)|}{10}.
$$

**The bound is sharp.** With nine vertices and just one edge, the smallest transversal has size one, exactly $(9+1)/10$.

## The idea of the proof

In the last of the reduced cases, a counterexample would have 63 vertices and 26 edges, so every transversal would need at least nine vertices. Label the edges, so that each vertex becomes the set of edges containing it. The proof finds four disjoint triples among fourteen of these labels and uses them to construct a transversal of size at most eight.

[Follow the argument through the Lean sources →](CONTENTS.md#lean-proof)

## Verification

The [independent replay](audits/independent-review.md) compiled **all 26,804 modules** of the same Lean sources with Lean 4.37.0. The theorem uses only Lean’s three standard axioms.

<details>
<summary>Lean statement and axiom report</summary>

The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

```lean
∀ (H : Hypergraph) (t : Nat),
  H.Valid → H.Tau t → 10 * t ≤ H.n + H.m
```

[Final theorem](lean/src/RankNineCoefficientFinal22.lean) · [Explicit type check](verification/Check.lean) · [Lean output](audits/theorem-output.txt)

</details>

<details>
<summary>What was checked for v1.0.0?</summary>

The release incorporates the memory limits needed by 17 modules. A [targeted recheck](audits/independent-review.md#release-recheck) rebuilt all 17 and reproduced the original compiled objects and logs byte for byte.

A separate full build of the release checkout stopped intentionally after 3,741 modules. The complete verification above refers to the earlier independent replay of the same Lean sources.

</details>

---

Open Math Lab developed this proof with AI assistance. Formal verification establishes neither priority nor publication acceptance.

[Related work](preprints/The-symmetric-transversal-coefficient-at-uniformity-nine-December-22-2026/README.md#related-work) · [History](history.md)
