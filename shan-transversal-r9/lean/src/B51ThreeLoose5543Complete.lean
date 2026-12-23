import B51ThreeLoose5543Physical
import B51TwoFinalHole1
set_option autoImplicit false
macro "b51ThreeLoose5543SharedPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "SH_at_most_one_common" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.at_most_one_common
local notation "SH_star_iff" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "SH_outer_point_info" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "SH_outerMatching" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "SH_outer_matching_length" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "SH_star_anchor_outer" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "SH_outer_matching_separated" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "SH_outer_support_subset" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "SH_degree_point_count_identity" => b51ThreeLoose5543SharedPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51ThreeLoose

theorem actual_5543_shared_hole_checked_from_rows_replay (hRows : B51Zero.Hole5543Rows)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h3d : twoHits (clear H Q) d=3)
    {w : List Nat} (hwg : w∈physicalHoleList (clear H Q) g)
    (hwd : w∈physicalHoleList (clear H Q) d) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let A := SH_outerMatching hH hK hSub e (SH_star_anchor_outer ha he)
  let B := SH_outerMatching hH hK hSub f (SH_star_anchor_outer ha hf)
  let C := SH_outerMatching hH hK hSub g (SH_star_anchor_outer ha hg)
  let D := SH_outerMatching hH hK hSub d (SH_star_anchor_outer ha hd)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  have hHole : ∃ w∈K.edges,w∉C.support ∧ w∉D.support := ⟨w,(physicalHole_spec.mp hwg).1,
    hole_not_in_outer_support hH hK hSub (SH_star_anchor_outer ha hg) hwg,
    hole_not_in_outer_support hH hK hSub (SH_star_anchor_outer ha hd) hwd⟩
  have hr : FourPhysicalRainbow A B C D := B51Zero.physical_5543_with_common_hole hRows hK.2.1 hmK A B C D
    (SH_outer_support_subset hH hK hSub _) (SH_outer_support_subset hH hK hSub _)
    (SH_outer_support_subset hH hK hSub _) (SH_outer_support_subset hH hK hSub _)
    ((SH_outer_matching_length hH hK hSub _).trans h5e) ((SH_outer_matching_length hH hK hSub _).trans h5f)
    ((SH_outer_matching_length hH hK hSub _).trans h4g) (Nat.le_of_eq ((SH_outer_matching_length hH hK hSub _).trans h3d).symm)
    hHole (SH_outer_matching_separated hH ha he hf hef) (SH_outer_matching_separated hH ha he hg heg)
    (SH_outer_matching_separated hH ha he hd hed) (SH_outer_matching_separated hH ha hf hg hfg)
    (SH_outer_matching_separated hH ha hf hd hfd) (SH_outer_matching_separated hH ha hg hd hgd)
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN hr

theorem actual_loose_5543_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm looseTriples) : False := by
  by_cases hShared : ∃ w, w∈physicalHoleList (clear H Q) g ∧ w∈physicalHoleList (clear H Q) j
  · obtain ⟨w,hwg,hwj⟩ := hShared
    exact actual_5543_shared_hole_checked_from_rows_replay B51Zero.certified_5543_common_hole
      hH ht hm hQ hQ4 ha he hf hg hj hN h5e h5f h4g h3j hwg hwj
  · exact actual_loose_5543_no_common_hole_checked
      hH ht hm hQ hQ4 ha he hf hg hj hN h5e h5f h4g h3j hFree hU hMaskU hShared

#print axioms actual_loose_5543_checked
end ShanRankNineArithmetic.B51Geometry
