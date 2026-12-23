import B51ThreeCommon5552Numeric
import B51ThreeCommon5542Physical
set_option autoImplicit false
set_option maxHeartbeats 5000000
macro "b51FullPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_outerMatching" => b51FullPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51FullPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51FullPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51FullPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51FullPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "RT_degree_point_count_identity" => b51FullPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity

local notation "RT_at_most_one_common" => b51FullPriv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => b51FullPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_outer_point_info" => b51FullPriv% ShanRankNineArithmetic.B50Common.outer_point_info

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon

theorem actual_common_5552_representatives_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h5g : twoHits (clear H Q) g=5)

    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {FD : List Nat} (hFD : FD=dCenter∨FD=dLeaf)
    (rFD : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset j (RT_star_anchor_outer ha hj)) FD) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  let A := RT_outerMatching hH hK hSub e (RT_star_anchor_outer ha he)
  let B := RT_outerMatching hH hK hSub f (RT_star_anchor_outer ha hf)
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hSub l hl).support ⊆ V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hl hx)
  obtain ⟨EA,hEA,rA⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha he))
    ((RT_outer_matching_length hH hK hSub _).trans h5e)
  obtain ⟨EB,hEB,rB⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hf))
    ((RT_outer_matching_length hH hK hSub _).trans h5f)
  obtain ⟨EC,hEC,rC⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hg))
    ((RT_outer_matching_length hH hK hSub _).trans h5g)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have sepM {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) :
      EdgeSeparate (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu))
        (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) := RT_outer_matching_separated hH ha hu hv hne
  have ap {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v)
      {E F : List Nat}
      (hE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (hF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS _) (hS _) hE hF (sepM hu hv hne)
  have mem {u : List Nat} (hu : u∈H.star a) (hju : j≠u)
      {E : List Nat} (hE : E∈matchings 5 (List.range 10))
      (rE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E) :
      E∈commonFull FD := by
    exact List.mem_filter.mpr ⟨hE,Bool.and_eq_true_iff.mpr
      ⟨actual_common_pair_avoids_triples hH ha hu hV hMasks rE,ap hj hu hju rFD rE⟩⟩
  have compat {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a)
      (hju : j≠u) (hjv : j≠v) (huv : u≠v) {E F : List Nat}
      (rE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (rF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      CommonCompat FD E F := ⟨ap hu hv huv rE rF,actual_three_links_no_common_rainbow hH ht hm hQ hQ4 ha hj hu hv
        (by simp [hju,hjv,huv]) hV hMasks rFD rE rF⟩
  exact common5552_representatives_numeric hFD (mem he hej.symm hEA rA) (mem hf hfj.symm hEB rB)
    (mem hg hgj.symm hEC rC)
    (compat hg he hgj.symm hej.symm heg.symm rC rA)
    (compat hg hf hgj.symm hfj.symm hfg.symm rC rB)
    (compat he hf hej.symm hfj.symm hef rA rB)

theorem actual_common_size_two_align
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {j : List Nat} (hj : j∈H.star a)
    (h2j : twoHits (clear H Q) j=2)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples) :
    ∃ (W : List (List Nat)) (FD : List Nat), W.Perm (clear H Q).edges ∧
      ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w W)).Perm commonTriples ∧
      (FD=dCenter∨FD=dLeaf) ∧
      represents W (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset j (RT_star_anchor_outer ha hj)) FD := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let hJ := RT_star_anchor_outer ha hj
  let D := RT_outerMatching hH hK hSub j hJ
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  have hDs : D.support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hJ hx)
  let ED := D.blocks.map (edgeMask V)
  have hRep : represents V D ED := represented_by_blocks V D
  have hCov : coversCommonOutside ED=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi10 := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hi10
    let w := label V i
    have hwK : w∈K.edges := hV.subset (label_mem hiV)
    have hZero := actual_common_outsider_degree_zero hK hV hVL hVN hMasks hi
    have hSupp : w∈D.support := by
      apply (outer_support_iff_not_physical_hole hH hK hSub hJ hwK).mpr
      intro hHole
      have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
      have hMem : j∈anchorHoleLines H K a w :=
        List.mem_filter.mpr ⟨hj,(List.mem_filter.mp hHole).2⟩
      have hPos := List.length_pos_of_mem hMem
      change degreeCountOn K w 3=0 at hZero
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      omega
    exact represented_support_index_hit hVN hiV hDs hRep hSupp
  have hD2 : ED.length=2 := by
    rw [List.length_map]
    exact (RT_outer_matching_length hH hK hSub hJ).trans h2j
  obtain ⟨p,q,hED⟩ := pair_list hD2
  have hPair : ED⊆B51Zero.pairs := represented_masks_in_pairs hVL hDs hRep
  have hSep : ED.Pairwise (fun p q=>sep p q=true) := matching_edgeMasks_separate hDs
  rw [hED] at hCov hPair hSep
  have hpq := (List.pairwise_cons.mp hSep).1 q (by simp)
  obtain ⟨R,P,b,hRP,hP,hMapT,hDnormalize⟩ :=
    commonD_normalize_masks (p:=p) (q:=q) (hPair (by simp)) (hPair (by simp)) hpq hCov
  let W := reordered V P
  obtain ⟨hWN,_,hVW,_⟩ := reorder_ok hVN hVL hP
  have hWV : W⊆V := common_reordered_subset hVL hP
  have hW : W.Perm K.edges := ((List.perm_ext_iff_of_nodup hWN hVN).mpr
    (fun _=>⟨(fun h=>hWV h),(fun h=>hVW h)⟩)).trans hV
  have hpR := (List.Perm.of_eq hED).trans hRP
  have repR : represents V D R := fun d=>hpR.mem_iff.symm.trans (hRep d)
  have repD : represents W D (commonDTarget b) :=
    transport_rep (reorder_rep hVN hVL hP hDs repR) hDnormalize
  have hMasksW : ((triples7 K).map (fun w=>physicalTripleMask w W)).Perm commonTriples := by
    have hLift : ((triples7 K).map (fun w=>physicalTripleMask w W)) =
        ((triples7 K).map (fun w=>physicalTripleMask w V)).map (commonMoveTripleMask P) := by
      rw [List.map_map]
      exact List.map_congr_left (fun w _=>commonMoveTripleMask_physical w hVN hVL hP)
    rw [hLift]
    exact (hMasks.map (commonMoveTripleMask P)).trans hMapT
  have hTarget : commonDTarget b=dCenter∨commonDTarget b=dLeaf := by cases b <;> simp [commonDTarget]
  exact ⟨W,commonDTarget b,hW,hMasksW,hTarget,repD⟩
theorem actual_common_5552_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h5g : twoHits (clear H Q) g=5) (h2j : twoHits (clear H Q) j=2)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples) : False := by
  obtain ⟨W,FD,hW,hMasksW,hFD,hRep⟩ :=
    actual_common_size_two_align hH ht hm hQ hQ4 ha hj h2j hFree hV hMasks
  exact actual_common_5552_representatives_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h5f h5g
    hW hMasksW hFD hRep

#print axioms actual_common_size_two_align
#print axioms actual_common_5552_checked
end ShanRankNineArithmetic.B51Geometry
