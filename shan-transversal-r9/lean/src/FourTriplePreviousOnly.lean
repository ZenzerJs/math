import FourQuadT3ThreeAssembly
import FourTripleHighAdapter
import B51ThreeSizeTwoComplete
import B51TwoFinalHigh2
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero
def BlockProfile (H : Hypergraph) (Q : List Nat) (p : List Nat) : Prop :=
  ∀ a∈Q,(∀ e∈H.star a,threeHits (clear H Q) e=0) →
    ((H.star a).map (twoHits (clear H Q))).Perm p → False

/-- The high-sum and low-incidence steps are no longer parameters. This
 adapter is still conditional on four explicitly named physical profiles. -/
theorem all_of_previous
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3)
    (no5533 : BlockProfile H Q [5,5,3,3]) (no5443 : BlockProfile H Q [5,4,4,3])
    (no5543 : BlockProfile H Q [5,5,4,3]) (no5444 : BlockProfile H Q [5,4,4,4]) : False :=
  t3_three_dispatch hH ht hm hQ hQ4 h3
    (actual_t3_three_choose_star_without_size_two hH ht hm hd hQ hQ4 h3)
    (fun _ ha h=>fourTriple_no_sum18 certified_deficit_two_rows hH ht hm hQ hQ4 ha h)
    no5533 no5443 no5543 no5444
#print axioms all_of_previous
end ShanRankNineArithmetic.B51Geometry.Four4444
