import FourTripleStarInput
import B51ThreeCommon5443Complete
import Loose5443CurrentJoin
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero
theorem model5443
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3)
    (hp : ((H.star a).map (twoHits (clear H Q))).Perm [5,4,4,3]) : False := by
  let K := clear H Q
  obtain ⟨e,f,g,j,he,hf,hg,hj,hN,he',hf',hg',hj'⟩ := unpack_profile hH hp
  obtain ⟨U,x,y,z,hU,_,_,hxyz,hmodel⟩ := actual_three_residual_triple_models hH ht hm hQ hQ4 h3
  rcases hmodel with ⟨_,hmask⟩|⟨_,hmask⟩
  · have hh : ((triples7 K).map (fun t=>physicalTripleMask t U)).Perm B51ThreeCommon.commonTriples := by
      rw [show triples7 K=[x,y,z] from hxyz]
      exact List.Perm.of_eq hmask
    exact actual_common_5443_checked hH ht hm hQ hQ4 ha he hf hg hj hN he' hf' hg' hj' hFree hU hh
  · have hh : ((triples7 K).map (fun t=>physicalTripleMask t U)).Perm OML.Loose5443.loose := by
      rw [show triples7 K=[x,y,z] from hxyz]
      exact List.Perm.of_eq hmask
    exact LooseTransport20.physical_loose_5443_excluded hH ht hm hQ hQ4 ha he he' hf hg hj (reverse_ends hN) hf' hg' hj' hFree hU hh
#print axioms model5443
end ShanRankNineArithmetic.B51Geometry.Four4444
