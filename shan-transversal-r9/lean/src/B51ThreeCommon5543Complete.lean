import B51ThreeCommon5543Physical
import B51ThreeLoose5543Complete
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common B51ThreeCommon
theorem actual_common_5543_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples) : False := by
  by_cases hShared : ∃ w, w∈physicalHoleList (clear H Q) g ∧ w∈physicalHoleList (clear H Q) j
  · obtain ⟨w,hwg,hwj⟩ := hShared
    exact actual_5543_shared_hole_checked_from_rows_replay B51Zero.certified_5543_common_hole
      hH ht hm hQ hQ4 ha he hf hg hj hN h5e h5f h4g h3j hwg hwj
  · exact actual_common_5543_no_common_hole_checked
      hH ht hm hQ hQ4 ha he hf hg hj hN h5e h5f h4g h3j hFree hU hMaskU hShared

#print axioms actual_common_5543_checked
end ShanRankNineArithmetic.B51Geometry
