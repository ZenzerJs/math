import B51ThreeCommon5443D153380Physical

set_option autoImplicit false
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
def d80ReverseHue := (d80Hue.map Prod.fst).map d15Reverse
def d80ReverseCanonical : List (List Nat) := [[15,48,65],[15,80,33],[23,40,65],[23,72,33],[27,36,65],[27,68,33],[29,34,65],[29,66,33],[39,72,17],[39,80,9],[57,66,5],[57,68,3],[71,40,17],[71,48,9],[89,34,5],[89,36,3],[99,12,17],[99,20,9],[101,10,17],[101,18,9],[105,18,5],[105,20,3],[113,10,5],[113,12,3]]
theorem d80ReverseHue_exact : d80ReverseHue.Perm d80ReverseCanonical := by decide +kernel
theorem d80ReverseCanonical_rep : ([15,48,65] : List Nat)∈d80ReverseCanonical := by decide +kernel
theorem d80ReverseHue_distinct :
    d80ReverseHue.all (fun r=> !((d80Hue.map Prod.fst).contains r || (d65Hue.map Prod.fst).contains r ||
      (d33Hue.map Prod.fst).contains r || d33ReverseHue.contains r || (d15Hue.map Prod.fst).contains r ||
      d15ReverseHue.contains r || (c5443Hue.map Prod.fst).contains r))=true := by decide +kernel


end B51ThreeCommon
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common B51ThreeCommon

theorem actual_common_5443_descriptor_15_48_65_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    (hHueU : physical5443HoleCodes (clear H Q) U j f g ∈ d80ReverseCanonical) : False := by

  have hSwapMask : physical5443HoleCodes (clear H Q) U j g f ∈ d80Hue.map Prod.fst := by
    obtain ⟨x,hx,heq⟩ := List.mem_map.mp (d80ReverseHue_exact.symm.subset hHueU)
    have h := congrArg d15Reverse heq
    rw [d15Reverse_invol] at h
    change x=physical5443HoleCodes (clear H Q) U j g f at h
    exact h ▸ hx
  have hP : ([e,f,g,j] : List (List Nat)).Perm [e,g,f,j] :=
    List.Perm.cons e (List.Perm.swap g f [j])
  exact actual_common_5443_descriptor_15_33_80_checked hH ht hm hQ hQ4 ha he hg hf hj
    (hP.nodup_iff.mp hN) h5e h4g h4f h3j hFree hU hMaskU hSwapMask

#print axioms d80ReverseHue_exact
#print axioms d80ReverseCanonical_rep
#print axioms d80ReverseHue_distinct
#print axioms actual_common_5443_descriptor_15_48_65_checked
end ShanRankNineArithmetic.B51Geometry
