# Eventual affine periodicity in the Caro–Yuster component problem

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](../../CONTENTS.md#lean-proof) · [Verification](../../LEAN_VERIFICATION.md)

## Version notes

The manuscript retains its December 17, 2026 date. The v1.0.0 edition clarifies when unused colors matter, explains how the extension preserves old components and expands the discussion of earlier work in §8. The author byline is blank.

To typeset the five-page paper, run `tectonic --untrusted paper.tex` in this directory. The first run may fetch TeX resources. No TeX installation is needed to check the Lean proof.

## Related work

- [Caro and Yuster, Theorem 1.1 and Conjecture 1.4](https://math.haifa.ac.il/raphy/papers/edgecold.pdf#page=2) give the exact three-color graph case and formulate the general slope conjecture. The paper also provides the asymptotic lower bound.
- [Alon and Füredi, On the kernel of intersecting families](https://www.tau.ac.il/~nogaa/PDFS/Publications/On%20the%20kernel%20of%20intersecting%20families.pdf#page=2) give an earlier way to retain a bounded set of labels while preserving the required intersections. Applying that result to pairs of colors and original components gives a route to the asymptotic upper bound.
- [Lichev and Luo, Lemma 3.5](https://arxiv.org/pdf/2302.04487#page=8) follow monochromatic components through a blow-up to bound the size of a component’s shadow. The recurrence here concerns the number of components in each color.
- [Gishboliner, Krivelevich and Michaeli, Theorem 1.10 and §5](https://arxiv.org/pdf/2012.05155#page=7) provide related graph-case results through spanning trees and pair covers.

The references to Caro–Yuster and Lichev–Luo were checked on December 23, 2026 (UTC). The focus here is the general exact recurrence. The prior-art review found no earlier general recurrence, but its coverage was incomplete. We make no claim to the first proof of the slope or to historical priority.

## License

The manuscript, including [its source](paper.tex) and [PDF](paper.pdf), is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The [license text](LICENSE.txt) is included. The [MIT license](../../LICENSE) applies to the accompanying code.
