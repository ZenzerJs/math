import FourTripleStarInput
import B51ThreeCommon5543Complete
import B51ThreeLoose5543Complete
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero
theorem model5543
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3)
    (hp : ((H.star a).map (twoHits (clear H Q))).Perm [5,5,4,3]) : False := by
  let K := clear H Q
  obtain ⟨e,f,g,j,he,hf,hg,hj,hN,he',hf',hg',hj'⟩ := unpack_profile hH hp
  obtain ⟨U,x,y,z,hU,_,_,hxyz,hmodel⟩ := actual_three_residual_triple_models hH ht hm hQ hQ4 h3
  rcases hmodel with ⟨_,hmask⟩|⟨_,hmask⟩
  · have hh : ((triples7 K).map (fun t=>physicalTripleMask t U)).Perm B51ThreeCommon.commonTriples := by
      rw [show triples7 K=[x,y,z] from hxyz]
      exact List.Perm.of_eq hmask
    exact actual_common_5543_checked hH ht hm hQ hQ4 ha he hf hg hj hN he' hf' hg' hj' hFree hU hh
  · have hh : ((triples7 K).map (fun t=>physicalTripleMask t U)).Perm B51ThreeLoose.looseTriples := by
      rw [show triples7 K=[x,y,z] from hxyz]
      exact List.Perm.of_eq hmask
    exact actual_loose_5543_checked hH ht hm hQ hQ4 ha he hf hg hj hN he' hf' hg' hj' hFree hU hh
#print axioms model5543
end ShanRankNineArithmetic.B51Geometry.Four4444
