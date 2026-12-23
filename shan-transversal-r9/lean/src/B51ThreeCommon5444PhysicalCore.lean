import B51ThreeCommon5444Core
set_option autoImplicit false
set_option maxHeartbeats 1200000
macro "b51ThreeCommonPinPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_outerMatching" => b51ThreeCommonPinPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51ThreeCommonPinPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51ThreeCommonPinPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51ThreeCommonPinPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51ThreeCommonPinPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon

theorem common5444_shared_hole_is_center
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {f g d : List Nat} (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([f,g,d] : List (List Nat)).Nodup)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {w : List Nat} (hF : w∈physicalHoleList (clear H Q) f)
    (hG : w∈physicalHoleList (clear H Q) g) (hD : w∈physicalHoleList (clear H Q) d) :
    label V 0=w := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  have hwK := (physicalHole_spec.mp hF).1
  have hwV := hV.symm.subset hwK
  let i := codeIdx V w
  have hi' : V.idxOf w<V.length := List.idxOf_lt_length_iff.mpr hwV
  rw [physical_and_matching_indices_agree V w] at hi'
  have hi : i<10 := hVL ▸ hi'
  have hLabel : label V i=w := label_idx hwV
  have hLoad := common_physical_label_load hK hV hVL hVN hMasks hi
  rw [hLabel] at hLoad
  have hC := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
  have hThree : ([f,g,d] : List (List Nat))⊆anchorHoleLines H K a w := by
    intro l hl
    have heq : l=f∨l=g∨l=d := by simpa using hl
    rcases heq with rfl|rfl|rfl
    · exact List.mem_filter.mpr ⟨hf,(List.mem_filter.mp hF).2⟩
    · exact List.mem_filter.mpr ⟨hg,(List.mem_filter.mp hG).2⟩
    · exact List.mem_filter.mpr ⟨hd,(List.mem_filter.mp hD).2⟩
  have hLen := hN.length_le_of_subset hThree
  have hi0 : i=0 := by
    apply Classical.byContradiction
    intro hn
    have hBound := (by decide +kernel : ∀ k∈List.range 10,k≠0→commonTriples.countP (fun t=>t.testBit k)≤1)
      i (List.mem_range.mpr hi) hn
    change degreeCountOn K w 3=commonTriples.countP (fun t=>t.testBit i) at hLoad
    change 3≤(anchorHoleLines H K a w).length at hLen
    change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hC
    omega
  rw [hi0] at hLabel
  exact hLabel

theorem common5444_near_from_physical {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) (h4e : twoHits (clear H Q) e=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    (hCenter : (label V 0)∈physicalHoleList (clear H Q) e) :
    ∃ E∈pinNear,
      represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) E := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let hE := RT_star_anchor_outer ha he
  let M := RT_outerMatching hH hK hSub e hE
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  have hS : M.support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hE hx)
  obtain ⟨E,hEnear,hRep⟩ := physical_near_enumeration hVN hVL hS
    ((RT_outer_matching_length hH hK hSub hE).trans h4e)
  have hAllowed := actual_common_pair_avoids_triples hH ha he hV hMasks hRep
  have noHit : E.any (hit 0)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨d,hd,hHit⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rp⟩ := lift_edge hS hRep hd
    have h0 : 0<V.length := by omega
    have hw : label V 0∈V := label_mem h0
    have hidx : codeIdx V (label V 0)=0 := idx_label hVN h0
    have hbit := common_short_hit_true_bit hHit
    have hb' : d.testBit (codeIdx V (label V 0))=true := by rw [hidx]; exact hbit
    have hb : label V 0∈p := (rp _ hw).mpr hb'
    exact hole_not_in_outer_support hH hK hSub hE hCenter (List.mem_flatMap.mpr ⟨p,hp,hb⟩)
  have hOut : commonShortCover E=true := by
    refine Bool.and_eq_true_iff.mpr ⟨by simp [noHit],List.all_eq_true.mpr ?_⟩
    intro i hi
    have hiB := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hiB
    let w := label V i
    have hwK : w∈K.edges := hV.subset (label_mem hiV)
    have hLoad := common_physical_label_load hK hV hVL hVN hMasks hiB
    have h0 := (by decide +kernel : ∀ k∈([7,8,9] : List Nat),commonTriples.countP (fun t=>t.testBit k)=0) i hi
    have hSupp : w∈M.support := by
      apply (outer_support_iff_not_physical_hole hH hK hSub hE hwK).mpr
      intro hHole
      have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
      have hMem : e∈anchorHoleLines H K a w := List.mem_filter.mpr ⟨he,(List.mem_filter.mp hHole).2⟩
      have hPos := List.length_pos_of_mem hMem
      change degreeCountOn K w 3=commonTriples.countP (fun t=>t.testBit i) at hLoad
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      omega
    exact represented_support_index_hit hVN hiV hS hRep hSupp
  exact ⟨E,List.mem_filter.mpr ⟨hEnear,Bool.and_eq_true_iff.mpr ⟨hAllowed,hOut⟩⟩,hRep⟩


theorem common5444_leaf_cover
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {g j : List Nat} (hg : g∈H.star a) (hj : j∈H.star a) (hgj : g≠j)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {R RD : List Nat}
    (rC : represents V (RT_outerMatching hH (clear_valid hH Q)
      (clear_edges_sublist H Q).subset g (RT_star_anchor_outer ha hg)) R)
    (rD : represents V (RT_outerMatching hH (clear_valid hH Q)
      (clear_edges_sublist H Q).subset j (RT_star_anchor_outer ha hj)) RD) :
    B51ThreeCommon.outsideLeafCover R RD=true := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)
  have hCS : C.support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub (RT_star_anchor_outer ha hg) hx)
  have hDS : D.support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub (RT_star_anchor_outer ha hj) hx)
  apply List.all_eq_true.mpr
  intro i hi
  have hiB := (by decide : ∀ k∈([1,2,3,4,5,6] : List Nat),k<10) i hi
  have hiV : i<V.length := hVL ▸ hiB
  let w := label V i
  have hwK : w∈K.edges := hV.subset (label_mem hiV)
  have hLoad := common_physical_label_load hK hV hVL hVN hMasks hiB
  have h1 := (by decide +kernel : ∀ k∈([1,2,3,4,5,6] : List Nat),commonTriples.countP (fun t=>t.testBit k)=1) i hi
  have hCD : w∈C.support∨w∈D.support := by
    apply Classical.byContradiction
    intro hNone
    have hC' : w∈physicalHoleList K g := by
      apply Classical.byContradiction
      intro hh
      exact hNone (Or.inl ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hg) hwK).mpr hh))
    have hD' : w∈physicalHoleList K j := by
      apply Classical.byContradiction
      intro hh
      exact hNone (Or.inr ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hj) hwK).mpr hh))
    have hTwo : ([g,j] : List (List Nat))⊆anchorHoleLines H K a w := by
      intro t ht
      have heq : t=g∨t=j := by simpa using ht
      rcases heq with rfl|rfl
      · exact List.mem_filter.mpr ⟨hg,(List.mem_filter.mp hC').2⟩
      · exact List.mem_filter.mpr ⟨hj,(List.mem_filter.mp hD').2⟩
    have hTwoN : ([g,j] : List (List Nat)).Nodup := by simp [hgj]
    have hTwoL := hTwoN.length_le_of_subset hTwo
    have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
    change degreeCountOn K w 3=commonTriples.countP (fun t=>t.testBit i) at hLoad
    change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
    change 2≤(anchorHoleLines H K a w).length at hTwoL
    omega
  rcases hCD with hc|hd
  · exact Bool.or_eq_true_iff.mpr (Or.inl (represented_support_index_hit hVN hiV hCS rC hc))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (represented_support_index_hit hVN hiV hDS rD hd))

theorem common5444_relabel
    {K : Hypergraph} (hK : K.Valid) (hKm : K.edges.length=10)
    {U : List (List Nat)} (hU : U.Perm K.edges)
    (hMask : ((triples7 K).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    {P : List Nat} (hP : permOK P=true)
    (hMove : ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples)) :
    (reordered U P).Perm K.edges ∧
      ((triples7 K).map (fun w=>physicalTripleMask w (reordered U P))).Perm commonTriples := by
  let V := reordered U P
  have hUN := hU.nodup_iff.mpr hK.2.1
  have hUL := hU.length_eq.trans hKm
  obtain ⟨hVN,_,hUV,_⟩ := reorder_ok hUN hUL hP
  have hVU : V⊆U := common_reordered_subset hUL hP
  have hV : V.Perm K.edges := ((List.perm_ext_iff_of_nodup hVN hUN).mpr
    (fun _=>⟨(fun h=>hVU h),(fun h=>hUV h)⟩)).trans hU
  refine ⟨hV,?_⟩
  have hLift : ((triples7 K).map (fun w=>physicalTripleMask w V)) =
      ((triples7 K).map (fun w=>physicalTripleMask w U)).map (commonMoveTripleMask P) := by
    rw [List.map_map]
    exact List.map_congr_left (fun w _=>commonMoveTripleMask_physical w hUN hUL hP)
  change ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm commonTriples
  rw [hLift]
  exact (hMask.map (commonMoveTripleMask P)).trans hMove

theorem pin_rainbow_lift {V : List (List Nat)} {A B C D : Matching (List Nat)}
    {AE BE CE DE : List Nat} (hAS : A.support⊆V) (hBS : B.support⊆V) (hCS : C.support⊆V) (hDS : D.support⊆V)
    (rA : represents V A AE) (rB : represents V B BE)
    (rC : represents V C CE) (rD : represents V D DE) (h : pinRainbow AE BE CE DE=true) :
    FourPhysicalRainbow A B C D := by
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  have hps := h.1
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  have hpq := hq'.1.1
  have hqs := hq'.1.2
  have hpr := hr'.1.1
  have hqr := hr'.1.2
  have hrs := hr'.2
  obtain ⟨x,hx,hX⟩ := lift_edge hAS rA hp
  obtain ⟨y,hy,hY⟩ := lift_edge hBS rB hq
  obtain ⟨z,hz,hZ⟩ := lift_edge hCS rC hr
  obtain ⟨w,hw,hW⟩ := lift_edge hDS rD hs
  have sx : x⊆V := fun _ hk=>hAS (List.mem_flatMap.mpr ⟨x,hx,hk⟩)
  have sy : y⊆V := fun _ hk=>hBS (List.mem_flatMap.mpr ⟨y,hy,hk⟩)
  have sz : z⊆V := fun _ hk=>hCS (List.mem_flatMap.mpr ⟨z,hz,hk⟩)
  exact ⟨x,hx,y,hy,z,hz,w,hw,lift_sep hX hY sx hpq,lift_sep hX hZ sx hpr,lift_sep hX hW sx hps,
    lift_sep hY hZ sy hqr,lift_sep hY hW sy hqs,lift_sep hZ hW sz hrs⟩

#print axioms common5444_shared_hole_is_center
#print axioms common5444_near_from_physical
#print axioms common5444_leaf_cover
#print axioms pin_rainbow_lift
end ShanRankNineArithmetic.B51Geometry
