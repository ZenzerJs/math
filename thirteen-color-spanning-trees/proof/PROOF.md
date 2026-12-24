# The exact thirteen-color spanning-tree optimum: readable proof

**Scope (December 24, 2026).** This is the readable companion to the unconditional Lean 4.37.0 theorem `AllOrderUnconditional.literal_exact_thirteen`. The graph theorem has no external mathematical premises beyond standard Lean axioms. The separate comparison to the published covering bound uses a published theorem. This exposition credits Greig, Li and van Rees and Todorov for the earlier covering argument. No priority or journal acceptance is claimed. See the [verification and related work notes](../audits/independent-review.md).

## Statement

For a positive number of vertices n≥2, let T13(n) be the minimum over all thirteen-colorings of the edges of K_n of the maximum, over colors c and spanning trees S, of the number of edges of S of color c. For n≥3, write n=13h+s, 0≤s<13. Then
$$
T_{13}(n)=4h-1+\mathbf1_{s\ge1}+\mathbf1_{s\ge3}+\mathbf1_{s\ge6}+\mathbf1_{s\ge10}.
$$
At n=2 the value is 1. This is an exact all-order formula for conventional graph trees, with all colors allowed even when some are unused.

## Reduction to layer ranks

For any color, the maximum number of its edges in a spanning tree is equal to the sum of (size−1) over its connected monochromatic components. Indeed a forest in that color can have at most this rank, and a spanning forest of the components extends to a tree in K_n. Thus the quantity to minimize is the maximum monochromatic layer rank.

For upper bounds, it suffices to construct thirteen partitions whose blocks collectively cover every unordered pair; color an edge by any witnessing partition. Actual monochromatic components are contained in the chosen partition blocks and consequently their total rank is at most the partition rank. For lower bounds we start with actual monochromatic components, freely completing each to a clique because this does not change its rank. The resulting thirteen layer partitions cover every pair.

## Upper bound (already checked in Lean)

Use the following thirteen 4-subsets of the color set {0,…,12}, indexed from 0 to 12:
$$
\begin{array}{c|l}
0&1,4,6,10\\1&0,4,5,9\\2&3,4,8,12\\3&2,4,7,11\\4&0,1,2,3\\
5&1,9,11,12\\6&0,8,10,11\\7&3,7,9,10\\8&2,6,8,9\\
9&1,5,7,8\\10&0,6,7,12\\11&3,5,6,11\\12&2,5,10,12
\end{array}
$$
Each pair of indexed sets intersects and every color occurs four times. These finite properties are checkable directly. Take h copies of every indexed kind. The vertices carrying a color form a single main block of size 4h in that layer. This gives the bound 4h−1 at n=13h.

For n=13h+2, add two special vertices with main colors respectively {0,1,3,4,5,6} and {2,7,8,9,10,11}. Each special kind meets every one of the thirteen base kinds. The special pair forms a separate size-2 block in color 12. Therefore every color has rank at most 4h.

For n=13h+5, take h−1 uniform rounds, then a round of all thirteen kinds except kind 4, followed by extra kinds 1,6,10,0,5,9. There are 13h+5 copies and every color occurs at most 4h+2 times. For n=13h+9, take h uniform rounds followed by kinds 1,6,10,0,5,9,3,8,12; each color occurs at most 4h+3. This gives layer rank caps 4h+1 and 4h+2, respectively. Restricting these constructions and the n=13(h+1) construction to fewer vertices yields the proposed upper formula on all plateaus for h≥1.

For n≤5 use distinct colors on edges of K_5; for n≤9 use the twelve affine-plane triples on nine vertices, whose every pair lies on a line, and for n≤13 restrict the thirteen kinds above. These constructions give the three smaller plateaus. The finite table checks and partition-to-graph upper are in the verified modules Tree13InfiniteWitness, FamilyTreeUpper, PencilUpper and TreeUpperRestriction.

## A common crossing lemma

It suffices by monotonicity to prove lower bounds at the increasing jumps n=13h+s, s∈{1,3,6,10}. Write b=0,1,2,3 respectively, k=4h+b, r=k−1. Assume all thirteen layer ranks are at most r; every component size is then at most k.

For h≥1 every vertex lies in at least four nonsingleton components, since three would cover at most 3r<n−1 neighbors. A vertex v lies in exactly four: each vertex's incident ranks sum to at least n−1. Give a nonsingleton component of size u a cost u[(u−1)+r]≤2k(u−1), equivalent to (u−2)(k−u)≥0. The total cost over colors is at most 26kr, whereas if every vertex belonged to ≥5 active components it would be at least n(n−1+5r). The differences for b=0,1,2,3 are respectively 13h²+72h−5, 13h²+21h+6, 13h²+16h+8, and 13h²+57h+34, all positive.

Partition the other n−1 vertices into four parts by assigning each to one of the four colors in which it shares a component with v. Write b_i for these sizes, a_i for the ranks of the corresponding through components. Then b_i≤a_i≤r and a_i≥n−1−3r, equal to h+3 for b=0,3 and h+2 for b=1,2.

Let C(u)=2 floor(3u²/8), the maximum ordered pair count across four parts in a clique of size u. C(u) is monotone and C(x+1)+C(y+1)≤C(x+y+1) for x,y≥0. If both ranks positive the unrounded gap is 3(2xy−1)/4, which is ≥9/4 except x=y=1, a direct check; rounding costs less than 2. The zero-rank case is immediate. Thus a collection of components of total rank at most t has crossing supply at most C(t+1).

For a through color the crossing supply plus b_i(b_i−1) is at most a_i(a_i−1)+C(k−a_i); for each other color supply≤C(k). The first term uses the through clique after removal of v; no crossing pair lies within the assigned part, and the other components have residual rank at most r−a_i. Set peaks A=r(r−1), B=C(k). The through upper expression is ≤A directly: with u=k−1−a_i and a_i≥1, C(u+1)≤u(u+1)≤u(2a_i+u−1)=(k−1)(k−2)−a_i(a_i−1); u=0 is immediate. All crossing pairs are covered, and adding the assigned parts' within-pair counts gives (n−1)(n−2). Consequently nonnegative actual losses from the thirteen peaks total at most
$$
S=4A+9B-(n-1)(n-2).
$$
For b=0,1,2,3 its exact values are 3h²−35h+8, 3h²−h−2, 3h²+7h−2, 3h²−11h−10 respectively. A negative S already contradicts the hypothesis.

For each layer choose a largest component of size k−d_c and write D=sum d_c. All components outside the chosen largest in that layer jointly have rank ≤d_c. If D<n−1−3r, each vertex belongs to ≥4 largest blocks (otherwise its neighbors are covered by at most 3r+D), and hence
$$
D\le13k-4n.
$$

## First, second and fourth jumps: a single deficit charge

Assume h≥3 and b∈{0,1,3}; the small h cases are treated separately below. It is enough to consider S≥0. We prove D<h, ruling out b=0 and b=3 immediately and reducing b=1 to an ordinary near-cover.

An outside color with deficit d has supply at most C(k−d)+C(d+1), and also at most [3(k−d)+4](k−1)/4. The second bound follows from 4C(u)≤(3u+4)(u−1) for u≥1 (check u=1,2,3 and use the real bound for u≥4) and the largest-component cap. In these three cases C(k)≥3(k²−1)/4. Thus if d≥h, the loss is at least (3d−1)(k−1)/4. At d=h this exceeds S in each case: for b=0 it is at least (3h−1)(4h−1)/4=3h²−7h/4+1/4; for b=1 it is 3h²−h>S; for b=3 it is larger than the second bound and S is smaller. So d<h. For positive d<h, the splitting bound shows loss ≥(3/2)[d(k−d−1)−1]≥(9/2)hd−3/2≥4hd, using h≥3 and k≥4h.

For a through layer let u=r−a_i≥d, with u≤3h−1. Its loss is bounded below by
$$
u(2k-9/2-7u/4)-3/4.
$$
This is nonnegative for u≥1; for u=0 the actual loss is nonnegative since C(1)=0. If u≥h and u≤2h the lower bound is at least h(9h/2−9/2)−3/4. If u≥2h and u≤3h−1 it is at least 2h(11h/4−11/4)−3/4. For h≥3 both exceed S_second=3h²−h−2 (the difference in the first inequality is (3h²−7h+5/2)/2, in the second (5h²−9h+5/2)/2, positive). Thus u<h. Then loss ≥u(25h/4−7/2)≥4hu≥4hd. Summing all thirteen gives 4hD≤S≤3h²−h−2<4h². Hence D<h, and the incidence bound D≤13k−4n respectively reads D≤−4, D≤1, D≤−1. The first and fourth are absurd.

### Second-jump endpoint, without the published covering theorem

In the second-jump case D≤1. The following direct weighted-intersection argument is adapted to the rank setting from the ordinary covering-counting method associated with Todorov and Greig–Li–van Rees.

If D=1, all vertices have main-block degree exactly four because the total main incidence is 13k−1=4n. There is exactly one short main block of size k−1, the other twelve have size k, and at most one pair is uncovered by the main blocks (it would be supplied by the only possible residual rank-one component). Choose a full block B0 containing neither endpoint of that pair, if it exists: the two endpoints belong together to at most eight main blocks, and the short block adds at most one more forbidden choice. If no pair is missing, choose any full block. All pairs incident to B0 are thus covered by the main blocks.

Let the other twelve blocks be B_j, with t_j=|B0∩B_j| and d_j=t_j−h (an integer, possibly negative). Since every vertex of B0 has degree4, the sum t_j=3k=12h+3 and sum d_j=3. Every vertex x outside B0 lies in exactly four of those blocks, and their intersections with B0 cover the k points of B0. Therefore sum_{j:x∈B_j} d_j≥k−4h=1. Summing over the n−k=9h+2 outside vertices gives
$$
9h+2\le \sum_j d_j(|B_j|-t_j).
$$
For a full block the summand equals 3h d_j−d_j(d_j−1), and for the short block it is 3h d_j−d_j². Since d_j is an integer all the subtracted terms are nonnegative. The right hand side is at most 3h sum d_j=9h, a contradiction.

If D=0, all blocks are full and cover every pair. Total main incidence is 4n+1, so one vertex has degree5 and every other has degree4. Choose B0 avoiding that high vertex (at most five blocks contain it). The offsets d_j again sum to three. There are 9h+1 outside degree-four vertices, each contributes at least one by the same argument. The one high vertex contributes at least the sum of all negative d_j (any subset sum is at least this quantity). Hence
$$
9h+1+\sum_{d_j<0}d_j\le \sum_jd_j(k-t_j)=9h-\sum_jd_j(d_j-1).
$$
Rearranging, 1≤−sum_{d_j<0}d_j²−sum_{d_j≥0}d_j(d_j−1)≤0, a contradiction. This excludes D=0 and D=1 without appealing to GLR's theorem.

For first and fourth h=1,2, the crossing slack is negative, which already proves the lower bound. For the second h=2, S=8, outside loss for positive d is ≥5d and through loss ≥23d/4: these follow respectively by the outside split/ratio bounds with h=2 and the through bound with u≤4, or by a finite check of 1≤d≤8, 4≤a_i≤8. Thus D≤1, the main incidence argument and the weighted-intersection endpoint give the same contradiction. For h=1 second jump (n=16,k=5), S=0. Through a_i≥3 and the a=3 loss is positive, hence all four through cliques have size5. Every outside layer not containing a size5 clique has crossing capacity at most 14 (partition the rank≤4 among components of order≤4), smaller than C(5)=18. Hence all thirteen layers have a size5 main block, exhausting their ranks. Every vertex has degree≥4, the total incidence65 forces one degree5 vertex and fifteen degree4. For distinct vertices main pair-multiplicity λ≤2, since every degree4 vertex has exactly one repeat occurrence and at most one vertex has degree5. The total excess pair incidence is 13·10−120=10, so the collision count sum C(λ,2)=10. But on the block side, the sum of the 78 intersection sizes is 15·6+10=100; C(j,2)≥j−1 gives collision count ≥22, contradiction. The actual n16 theorem was previously Lean verified.

## Third jump

The third-jump all-h proof in the [companion note](third-jump-all-h.md) gives D≤2 by exploiting crossing losses. The D=1,2 cases are contradicted using two-sided pair collision moments; the D=0 case is contradicted by the elementary argument rederived from GLR's ordinary covering obstruction (Theorem 3.5). All steps, including the all-h positivity and the D0 quadratic identity, have been separately audited; the unconditional all-h graph theorem is checked in ThirdJumpGeneral.third_exact_unconditional.

## Small orders and conclusion

At h=0, lower bounds at n=3,6,10 follow respectively from a nonempty edge set and the elementary count that a layer of rank r spans at most C(r+1,2) edges. With 13 layers, rank cap1 gives at most 13 edges <15 at n6; rank cap2 gives at most39 edges <45 at n10. The remaining n≤13 follow by monotonicity and the upper construction. For h≥1 all four jumps have now been established, and monotonicity carries their lower bounds to the next jump, so the exact expression follows at every n≥3. n=2 trivially gives1.

## Consequence for the published upper-bound question

Write φ(13,n) for the minimum possible largest block size in a cover of all vertex pairs by thirteen subsets, as in the clique-cover bound of Gishboliner–Krivelevich–Michaeli (GKM). Their finite upper bound on the number of same-color edges is φ(13,n)−1. For h≥2, the published covering result of Greig–Li–van Rees gives C(13h+2,4h+1,2)=14, and restricting the thirteen-block construction at n=13h+5 gives φ(13,13h+2)≤4h+2 (blocks may be padded if required, without exceeding the cap). Hence φ(13,13h+2)=4h+2. Our exact graph formula gives T13(13h+2)=4h, so the GKM upper bound is one edge too high. In particular n=28 yields T13=8 versus φ−1=9. In the usual scaled discrepancy convention the gap is thirteen. The exact tree theorem requires no external mathematical premise; this comparison uses the published covering theorem and is not claimed as a separately verified Lean theorem. A bounded historical audit is documented in the [verification notes](../audits/independent-review.md); priority is not established.

## Provenance and formalization

- Greig, M.; Li, P. C.; van Rees, G. H. J., *Covering Designs on 13 Blocks Revisited*, Utilitas Mathematica **70** (2006), 221–261. [Publisher volume index](https://combinatorialpress.com/um/vol70/), [author manuscript, Theorem 8.1](https://citeseerx.ist.psu.edu/document?doi=539c8208e8dd780a564e2d51f800037bbce9bbbe&repid=rep1&type=pdf#page=45). The earlier covering obstruction is background/attribution, not an axiom of this ordinary proof.
- Gishboliner, Krivelevich and Michaeli, *Discrepancies of spanning trees and Hamilton cycles*, JCTB 154 (2022), 262–291, [preprint](https://arxiv.org/pdf/2012.05155). The exact n=13h+2 construction and published ordinary covering value give a negative answer to their finite upper-bound-tightness question; novelty/priority require separate literature review.
- Formal endpoints: `AllOrderUnconditional.exact_thirteen` (n≥3), `exact_thirteen_two` (n=2), `exact_formula` (n≥2), and `literal_exact_thirteen` (the graph formulation). Strict compilation reports precisely propext, Classical.choice and Quot.sound. The entire [source dependency tree and replay script](../lean/) are included in this repository.
