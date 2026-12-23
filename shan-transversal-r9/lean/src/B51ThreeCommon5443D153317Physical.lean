import B51ThreeCommon5443D151733Physical
import B51ThreeCommon5443D159617Physical
set_option autoImplicit false
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
def d33ReverseHue := (d33Hue.map Prod.fst).map d15Reverse
theorem d33ReverseHue_eq : d33ReverseHue=[[15,33,17],[15,65,17],[23,33,9],[23,65,9],[27,33,5],[27,65,5],[29,33,3],[29,65,3],[39,9,65],[39,17,65],[57,3,65],[57,5,65],[71,9,33],[71,17,33],[89,3,33],[89,5,33],[99,9,5],[99,17,5],[101,9,3],[101,17,3],[105,3,17],[105,5,17],[113,3,9],[113,5,9]] := by decide +kernel
theorem d33ReverseHue_distinct :
    d33ReverseHue.all (fun r=> !((d33Hue.map Prod.fst).contains r || (d15Hue.map Prod.fst).contains r || d15ReverseHue.contains r || (c5443Hue.map Prod.fst).contains r))=true := by decide +kernel


end B51ThreeCommon
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common B51ThreeCommon

theorem actual_common_5443_descriptor_15_33_17_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    (hHueU : physical5443HoleCodes (clear H Q) U j f g ∈ d33ReverseHue) : False := by

  have hSwapMask : physical5443HoleCodes (clear H Q) U j g f ∈ d33Hue.map Prod.fst := by
    obtain ⟨x,hx,heq⟩ := List.mem_map.mp hHueU
    have h := congrArg d15Reverse heq
    rw [d15Reverse_invol] at h
    change x=physical5443HoleCodes (clear H Q) U j g f at h
    exact h ▸ hx
  have hP : ([e,f,g,j] : List (List Nat)).Perm [e,g,f,j] :=
    List.Perm.cons e (List.Perm.swap g f [j])
  exact actual_common_5443_descriptor_15_17_33_checked hH ht hm hQ hQ4 ha he hg hf hj
    (hP.nodup_iff.mp hN) h5e h4g h4f h3j hFree hU hMaskU hSwapMask

#print axioms d33ReverseHue_eq
#print axioms d33ReverseHue_distinct
#print axioms actual_common_5443_descriptor_15_33_17_checked
end ShanRankNineArithmetic.B51Geometry
