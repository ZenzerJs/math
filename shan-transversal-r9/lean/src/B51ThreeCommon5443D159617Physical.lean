import B51ThreeCommon5443D151796Physical
set_option autoImplicit false
namespace B51ThreeCommon
open B51Zero B51ThreeLoose

def d15Reverse (l : List Nat) : List Nat :=
  match l with
  | a::b::c::xs => a::c::b::xs
  | _ => l

theorem d15Reverse_invol (l : List Nat) : d15Reverse (d15Reverse l)=l := by
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b x =>
      cases x <;> rfl

def d15ReverseHue := (d15Hue.map Prod.fst).map d15Reverse
theorem d15ReverseHue_eq : d15ReverseHue=[[15,96,17],[23,96,9],[27,96,5],[29,96,3],[39,24,65],[57,6,65],[71,24,33],[89,6,33],[99,24,5],[101,24,3],[105,6,17],[113,6,9]] := by decide +kernel
theorem d15ReverseHue_distinct :
    d15ReverseHue.all (fun r=> !((d15Hue.map Prod.fst).contains r || (c5443Hue.map Prod.fst).contains r))=true := by decide +kernel

end B51ThreeCommon

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common B51ThreeCommon

theorem actual_common_5443_descriptor_15_96_17_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    (hHueU : physical5443HoleCodes (clear H Q) U j f g ∈ d15ReverseHue) : False := by

  have hSwapMask : physical5443HoleCodes (clear H Q) U j g f ∈ d15Hue.map Prod.fst := by
    obtain ⟨x,hx,heq⟩ := List.mem_map.mp hHueU
    have h := congrArg d15Reverse heq
    rw [d15Reverse_invol] at h
    change x=physical5443HoleCodes (clear H Q) U j g f at h
    exact h ▸ hx
  have hP : ([e,f,g,j] : List (List Nat)).Perm [e,g,f,j] :=
    List.Perm.cons e (List.Perm.swap g f [j])
  exact actual_common_5443_descriptor_15_17_96_checked hH ht hm hQ hQ4 ha he hg hf hj
    (hP.nodup_iff.mp hN) h5e h4g h4f h3j hFree hU hMaskU hSwapMask

#print axioms d15ReverseHue_eq
#print axioms d15ReverseHue_distinct
#print axioms actual_common_5443_descriptor_15_96_17_checked
end ShanRankNineArithmetic.B51Geometry
