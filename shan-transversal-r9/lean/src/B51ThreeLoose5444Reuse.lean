import B51ThreeSizeTwoComplete
import B51Four5444Complete
set_option autoImplicit false
set_option maxHeartbeats 800000
macro "b51LooseMaxPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_outerMatching" => b51LooseMaxPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51LooseMaxPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51LooseMaxPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51LooseMaxPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51LooseMaxPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero
theorem lift_free_5444_under_load_two
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (hLoad : ∀ w∈(clear H Q).edges,degreeCountOn (clear H Q) w 3≤2)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let A := RT_outerMatching hH hK hSub e (RT_star_anchor_outer ha he)
  let B := RT_outerMatching hH hK hSub f (RT_star_anchor_outer ha hf)
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub d (RT_star_anchor_outer ha hd)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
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
      exact hb ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hf) hw).mpr hh)
    have hholeG : w∈physicalHoleList K g := by
      apply Classical.byContradiction
      intro hh
      exact hc ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hg) hw).mpr hh)
    have hholeD : w∈physicalHoleList K d := by
      apply Classical.byContradiction
      intro hh
      exact hd' ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hd) hw).mpr hh)
    have hThree : ([f,g,d] : List (List Nat))⊆anchorHoleLines H K a w := by
      intro l hl
      have heq : l=f∨l=g∨l=d := by simpa using hl
      rcases heq with rfl|rfl|rfl
      · exact List.mem_filter.mpr ⟨hf,(List.mem_filter.mp hholeF).2⟩
      · exact List.mem_filter.mpr ⟨hg,(List.mem_filter.mp hholeG).2⟩
      · exact List.mem_filter.mpr ⟨hd,(List.mem_filter.mp hholeD).2⟩
    have hThreeN : ([f,g,d] : List (List Nat)).Nodup := (List.nodup_cons.mp hN).2
    have hThreeL := hThreeN.length_le_of_subset hThree
    have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hw
    have hbnd : degreeCountOn K w 3≤2 := hLoad w hw
    change 3≤(anchorHoleLines H K a w).length at hThreeL
    change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
    omega
  have hR : FourPhysicalRainbow A B C D := B51Zero.physical_5444_with_rows B51Zero.all_5444_pinned_rows hK.2.1 hmK A B C D
    (RT_outer_support_subset hH hK hSub _) (RT_outer_support_subset hH hK hSub _)
    (RT_outer_support_subset hH hK hSub _) (RT_outer_support_subset hH hK hSub _)
    ((RT_outer_matching_length hH hK hSub _).trans h5e) ((RT_outer_matching_length hH hK hSub _).trans h4f)
    ((RT_outer_matching_length hH hK hSub _).trans h4g) (Nat.le_of_eq ((RT_outer_matching_length hH hK hSub _).trans h4d).symm)
    (RT_outer_matching_separated hH ha he hf hef) (RT_outer_matching_separated hH ha he hg heg)
    (RT_outer_matching_separated hH ha he hd hed) (RT_outer_matching_separated hH ha hf hg hfg)
    (RT_outer_matching_separated hH ha hf hd hfd) (RT_outer_matching_separated hH ha hg hd hgd)
    hCov
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN hR

theorem actual_loose_5444_checked {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    {x y z : Nat} (hXYZ : triples7 (clear H Q)=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=B51ThreeLoose.looseTriples) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  have hLoad : ∀ w∈K.edges,degreeCountOn K w 3≤2 := by
    intro w hw
    have hwV := hV.symm.subset hw
    let i := codeIdx V w
    have hi' : V.idxOf w<V.length := List.idxOf_lt_length_iff.mpr hwV
    rw [physical_and_matching_indices_agree V w] at hi'
    have hi : i<10 := hVL ▸ hi'
    have hLabel : label V i=w := label_idx hwV
    have hv := loose_physical_label_load hK hV hVL hVN hXYZ hMasks hi
    rw [hLabel] at hv
    rw [hv]
    exact (by decide +kernel : ∀ k∈List.range 10,
      (if (7:Nat).testBit k then 1 else 0)+(if (25:Nat).testBit k then 1 else 0)+(if (42:Nat).testBit k then 1 else 0)≤2)
        i (List.mem_range.mpr hi)
  exact lift_free_5444_under_load_two hH ht hm hQ hQ4 hLoad ha he hf hg hd hN h5e h4f h4g h4d hFree

#print axioms lift_free_5444_under_load_two
#print axioms actual_loose_5444_checked
end ShanRankNineArithmetic.B51Geometry
