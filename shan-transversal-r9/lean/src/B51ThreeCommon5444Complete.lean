import B51ThreeCommon5444Physical
import B51Four5444Complete
set_option autoImplicit false
set_option maxHeartbeats 800000
macro "b51CommonCompletePriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "CC_outerMatching" => b51CommonCompletePriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "CC_outer_matching_length" => b51CommonCompletePriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "CC_star_anchor_outer" => b51CommonCompletePriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "CC_outer_matching_separated" => b51CommonCompletePriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "CC_outer_support_subset" => b51CommonCompletePriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero
theorem actual_common_5444_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm B51ThreeCommon.commonTriples) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let A := CC_outerMatching hH hK hSub e (CC_star_anchor_outer ha he)
  let B := CC_outerMatching hH hK hSub f (CC_star_anchor_outer ha hf)
  let C := CC_outerMatching hH hK hSub g (CC_star_anchor_outer ha hg)
  let D := CC_outerMatching hH hK hSub d (CC_star_anchor_outer ha hd)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  by_cases hShared : ∃ w, w∈physicalHoleList K f ∧ w∈physicalHoleList K g ∧ w∈physicalHoleList K d
  · exact actual_common_5444_center_pin_checked hH ht hm hQ hQ4 ha he hf hg hd hN h5e h4f h4g h4d hFree hU hMasks hShared
  have hCov : ∀ w∈K.edges,w∈B.support∨w∈C.support∨w∈D.support := by
    intro w hw
    apply Classical.byContradiction
    intro hNo
    have hb : w∉B.support := fun h=>hNo (Or.inl h)
    have hc : w∉C.support := fun h=>hNo (Or.inr (Or.inl h))
    have hd' : w∉D.support := fun h=>hNo (Or.inr (Or.inr h))
    have hholeF : w∈physicalHoleList K f := by
      apply Classical.byContradiction
      intro hh
      exact hb ((outer_support_iff_not_physical_hole hH hK hSub (CC_star_anchor_outer ha hf) hw).mpr hh)
    have hholeG : w∈physicalHoleList K g := by
      apply Classical.byContradiction
      intro hh
      exact hc ((outer_support_iff_not_physical_hole hH hK hSub (CC_star_anchor_outer ha hg) hw).mpr hh)
    have hholeD : w∈physicalHoleList K d := by
      apply Classical.byContradiction
      intro hh
      exact hd' ((outer_support_iff_not_physical_hole hH hK hSub (CC_star_anchor_outer ha hd) hw).mpr hh)
    exact hShared ⟨w,hholeF,hholeG,hholeD⟩
  have hR : FourPhysicalRainbow A B C D := B51Zero.physical_5444_with_rows B51Zero.all_5444_pinned_rows hK.2.1 hmK A B C D
    (CC_outer_support_subset hH hK hSub _) (CC_outer_support_subset hH hK hSub _)
    (CC_outer_support_subset hH hK hSub _) (CC_outer_support_subset hH hK hSub _)
    ((CC_outer_matching_length hH hK hSub _).trans h5e) ((CC_outer_matching_length hH hK hSub _).trans h4f)
    ((CC_outer_matching_length hH hK hSub _).trans h4g) (Nat.le_of_eq ((CC_outer_matching_length hH hK hSub _).trans h4d).symm)
    (CC_outer_matching_separated hH ha he hf hef) (CC_outer_matching_separated hH ha he hg heg)
    (CC_outer_matching_separated hH ha he hd hed) (CC_outer_matching_separated hH ha hf hg hfg)
    (CC_outer_matching_separated hH ha hf hd hfd) (CC_outer_matching_separated hH ha hg hd hgd)
    hCov
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN hR

#print axioms actual_common_5444_checked
end ShanRankNineArithmetic.B51Geometry
