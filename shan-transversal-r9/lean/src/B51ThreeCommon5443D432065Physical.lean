import B51ThreeCommon5443D43580Physical

set_option autoImplicit false
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
def d43ReverseHue := (d43Hue.map Prod.fst).map d15Reverse
def d43ReverseCanonical : List (List Nat) := [[43,20,65],[43,68,17],[43,80,5],[45,18,65],[45,66,17],[45,80,3],[51,12,65],[51,68,9],[51,72,5],[53,10,65],[53,66,9],[53,72,3],[75,20,33],[75,36,17],[75,48,5],[77,18,33],[77,34,17],[77,48,3],[83,12,33],[83,36,9],[83,40,5],[85,10,33],[85,34,9],[85,40,3]]
theorem d43ReverseHue_exact : d43ReverseHue.Perm d43ReverseCanonical := by decide +kernel
theorem d43ReverseCanonical_rep : ([43,20,65] : List Nat)∈d43ReverseCanonical := by decide +kernel
theorem d43ReverseHue_distinct :
    d43ReverseHue.all (fun r=> !((d43Hue.map Prod.fst).contains r || (d80Hue.map Prod.fst).contains r || d80ReverseCanonical.contains r ||
      (d65Hue.map Prod.fst).contains r ||
      (d33Hue.map Prod.fst).contains r || d33ReverseHue.contains r || (d15Hue.map Prod.fst).contains r ||
      d15ReverseHue.contains r || (c5443Hue.map Prod.fst).contains r))=true := by decide +kernel


end B51ThreeCommon
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common B51ThreeCommon

theorem actual_common_5443_descriptor_43_20_65_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    (hHueU : physical5443HoleCodes (clear H Q) U j f g ∈ d43ReverseCanonical) : False := by

  have hSwapMask : physical5443HoleCodes (clear H Q) U j g f ∈ d43Hue.map Prod.fst := by
    obtain ⟨x,hx,heq⟩ := List.mem_map.mp (d43ReverseHue_exact.symm.subset hHueU)
    have h := congrArg d15Reverse heq
    rw [d15Reverse_invol] at h
    change x=physical5443HoleCodes (clear H Q) U j g f at h
    exact h ▸ hx
  have hP : ([e,f,g,j] : List (List Nat)).Perm [e,g,f,j] :=
    List.Perm.cons e (List.Perm.swap g f [j])
  exact actual_common_5443_descriptor_43_5_80_checked hH ht hm hQ hQ4 ha he hg hf hj
    (hP.nodup_iff.mp hN) h5e h4g h4f h3j hFree hU hMaskU hSwapMask

#print axioms d43ReverseHue_exact
#print axioms d43ReverseCanonical_rep
#print axioms d43ReverseHue_distinct
#print axioms actual_common_5443_descriptor_43_20_65_checked
end ShanRankNineArithmetic.B51Geometry
