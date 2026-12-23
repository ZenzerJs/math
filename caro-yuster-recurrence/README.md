# Eventual affine periodicity in the Caro–Yuster component problem

**[Read the paper (PDF)](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/paper.pdf)** · [Download v1.0.0](https://github.com/ZenzerJs/math/releases/tag/caro-yuster-v1.0.0) · [Verify with Lean](LEAN_VERIFICATION.md)

Color every edge of a complete $r$-uniform hypergraph on $n$ vertices with one of $k$ colors. For each color, count the connected components containing at least one edge. How large can we make the smallest of these $k$ counts?

Write $f(n,k,r)$ for that maximum. The main result is an **exact eventual recurrence**.

**Theorem.** For each fixed $r\ge 2$ and $k\ge r+1$, there are positive integers $P,D$ and a threshold $N\ge r$ such that

$$
f(n+P,k,r)=f(n,k,r)+D \qquad (n\ge N).
$$

Once $n$ reaches the threshold, adding $P$ vertices raises the optimum by exactly $D$. The same increment works in every residue class.

## The idea of the proof

Adding edges can merge components of the same color. The construction assigns each new vertex an old vertex as its owner. Reserved edges supply new components. Along any chain of the remaining edges in one color, the owners stay in a single old component.

A finite collection of integer plans gives a common step size. For large $n$, the integer residual $P f(n,k,r)-Dn$ is bounded and nondecreasing along each residue class modulo $P$. It must eventually stop changing.

[Follow the argument through the Lean source →](CONTENTS.md#lean-proof)

## Verification

The [standalone proof](lean/CaroYusterExact.lean) imports only `Std`. All four principal declarations passed a fresh Lean 4.37.0 replay and [explicit type checks](verification/Check.lean).

<details>
<summary>Lean statement and axiom report</summary>

The combined theorem is `CaroYuster.periodicity_with_slope`.

```lean
∀ {k r : Nat}, r + 1 ≤ k → 2 ≤ r →
  ∃ P D N : Nat, 0 < P ∧ 0 < D ∧ r ≤ N ∧
    (∀ n, N ≤ n → f (n + P) k r = f n k r + D) ∧
    r * D ≤ P ∧
    (∀ a b, z k r a b ↔ 0 < b ∧ a * P ≤ b * (P - r * D))
```

Lean reported only `propext`, `Classical.choice` and `Quot.sound`.

[Statement and axiom output](audits/Check.txt) · [Verification record](audits/independent-review.md)

</details>

<details>
<summary>How does this relate to the conjectured slope?</summary>

For each coloring, take the largest number of vertices incident with any one color. Let $q(m,k,r)$ be the minimum of that maximum over colorings on $m$ vertices. Put $z_{k,r}=\inf_{m\ge r} q(m,k,r)/m$.

The recurrence identifies $D/P=(1-z_{k,r})/r$, the slope in [Caro and Yuster’s Conjecture 1.4](https://math.haifa.ac.il/raphy/papers/edgecold.pdf#page=2). The theorem gives an eventual period. It leaves the least period and earliest threshold undetermined.

</details>

---

Open Math Lab developed this proof with AI assistance. The [literature notes](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/README.md#related-work) discuss earlier results and the limits of the priority review.

[History](history.md) · [MIT code license](LICENSE) · [CC BY 4.0 manuscript license](preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/LICENSE.txt)
