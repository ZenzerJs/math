# Verification of the general exact recurrence

**Formally verified** · Lean 4.37.0 · [Run summary](PASS.json)

The standalone proof passed a fresh build. The separate [statement file](../verification/Check.lean) imported the resulting object and applied all four declarations to their explicit types. The [transcript](Check.txt) reports exactly `propext`, `Classical.choice` and `Quot.sound` for each.

## Main result

For every $r\ge2$ and $k\ge r+1$, the theorem provides positive integers $P,D$ and $N\ge r$ with

$$
f(n+P,k,r)=f(n,k,r)+D \quad\text{for every } n\ge N.
$$

The [combined theorem](../lean/CaroYusterExact.lean#L2188) also identifies $z_{k,r}=(P-rD)/P$. The separate [slope lemma](../lean/CaroYusterExact.lean#L2165) assumes a recurrence. The combined proof discharges that premise by applying [periodicity](../lean/CaroYusterExact.lean#L2103).

## Points to check

**Which quantity is optimized?** For each coloring, take the smallest number of nontrivial components over the colors, then maximize over colorings. An unused color contributes zero. In contrast, $q$ minimizes the largest color support. The [definitions](../lean/CaroYusterExact.lean#L473-L506) distinguish the two orders of optimization.

**Why do old components survive?** An old edge keeps its color. A new, nonreserved edge gets its color from a proxy edge on the owners. Its owners therefore lie in one original component of that color. Two intersecting nonreserved edges of that color share an owner, so the original component cannot change along a chain. The reserved lines remain isolated. This is the key to the [component-preserving extension](../lean/CaroYusterExact.lean#L1209).

**Why is the increment eventually uniform?** A common step $P$ initially gives an increment $d_n$ that may depend on the order. The estimates give $(D-d_n)n\le P(B+D)$ with $d_n\le D$. Integrality forces $d_n=D$ for large $n$. The bounded, nondecreasing integer residual then stabilizes in each residue class. The point where monotonicity begins need not be the final threshold.

## Standalone replay

A separate Linux run on December 23, 2026 (UTC) compiled the single Lean file from source using Lean 4.37.0 and `--trust=0 -DwarningAsError=true`. The supplied receipt records an exit code of zero, 23.262 seconds elapsed and 633,044 KiB peak resident memory. The source, toolchain pin, manifest, replay script and [compiler transcript](CaroYusterExact.txt) matched the files here byte for byte.

The [machine-readable record](PASS.json) describes a different run that also compiled the explicit statement checks. Its timing is specific to that run.

## Scope and provenance

The recorded transcripts were produced by the [replay script](../verification/replay.py) for this repository. The original Lean file is preserved byte for byte, including its development comments. Its SHA-256 is `0cc7121d125dbf655e6ef56cae1c1e5e4f89435873ac4c29e6efdbd81d911ed7`.

The proof gives existence of a period. It does not determine the least period, the first valid threshold or numerical values of the support density for every parameter pair. Formal verification does not establish priority, authorship or publication acceptance.

[Replay instructions](../LEAN_VERIFICATION.md) · [Proof map](../CONTENTS.md#lean-proof) · [Related work](../preprints/Eventual-affine-periodicity-in-the-Caro-Yuster-component-problem-December-17-2026/README.md#related-work)
