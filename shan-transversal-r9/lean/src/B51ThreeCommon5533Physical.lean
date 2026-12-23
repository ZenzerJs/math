import B51ThreeCommon5533Numeric
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51ThreeCommonShortPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_at_most_one_common" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_outer_point_info" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "RT_degree_point_count_identity" => b51ThreeCommonShortPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon

theorem actual_common_5533_both_hole_center {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {g j : List Nat} (hg : g∈H.star a) (hj : j∈H.star a) (hgj : g≠j)
    (hg3 : twoHits (clear H Q) g=3) (hj3 : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples) :
    (label V 0)∈physicalHoleList (clear H Q) g ∧ (label V 0)∈physicalHoleList (clear H Q) j := by
  let K := clear H Q
  obtain ⟨hK,hmK,hDeg⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hgO := RT_star_anchor_outer ha hg
  have hjO := RT_star_anchor_outer ha hj
  have hVN := hV.nodup_iff.mpr hK.2.1
  have hVL := hV.length_eq.trans (show K.edges.length=10 from hmK)
  let X := (List.range 7).map (label V)
  have hMem {e : List Nat} (he : e∈H.star a) {w : List Nat} (hw : w∈physicalHoleList K e) : w∈X := by
    have hwK := (physicalHole_spec.mp hw).1
    have hwV := hV.symm.subset hwK
    let i := codeIdx V w
    have hi' : V.idxOf w<V.length := List.idxOf_lt_length_iff.mpr hwV
    rw [physical_and_matching_indices_agree V w] at hi'
    have hi10 : i<10 := hVL ▸ hi'
    have hLabel : label V i=w := label_idx hwV
    have hi7 : i<7 := by
      apply Classical.byContradiction
      intro hNot
      have hEq : i=7∨i=8∨i=9 := by omega
      have hiO : i∈([7,8,9] : List Nat) := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hEq
      have hZero := actual_common_outsider_degree_zero hK hV hVL hVN hMasks hiO
      rw [hLabel] at hZero
      have hOne := physicalHole_is_singleton_label hH hK hSub hDeg (RT_star_anchor_outer ha he) (hFree e he) hw
      have hBal := residual_10_degree_balance hK hmK hDeg hwK
      change degreeCountOn K w 3=degreeCountOn K w 1 at hBal
      change degreeCountOn K w 3=0 at hZero
      change 0<degreeCountOn K w 1 at hOne
      omega
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi7,hLabel⟩
  have hShared : ∃ w∈physicalHoleList K g,w∈physicalHoleList K j := by
    apply Classical.byContradiction
    intro hn
    have hNd : (physicalHoleList K g++physicalHoleList K j).Nodup :=
      List.nodup_append.mpr ⟨List.filter_sublist.nodup hK.2.1,List.filter_sublist.nodup hK.2.1,
        fun w hw v hv e=>hn ⟨w,hw,e ▸ hv⟩⟩
    have hh := hNd.length_le_of_subset
      (show physicalHoleList K g++physicalHoleList K j⊆X from
        fun w hw=>(List.mem_append.mp hw).elim (hMem hg) (hMem hj))
    have hGL := physicalHole_label_count hH hK hSub hgO
    have hJL := physicalHole_label_count hH hK hSub hjO
    change (physicalHoleList K g).length+2*twoHits K g=K.m at hGL
    change (physicalHoleList K j).length+2*twoHits K j=K.m at hJL
    change K.m=10 at hmK
    change twoHits K g=3 at hg3
    change twoHits K j=3 at hj3
    have hX : X.length=7 := rfl
    rw [List.length_append,hX] at hh
    omega
  obtain ⟨w,hwG,hwJ⟩ := hShared
  have hwK := (physicalHole_spec.mp hwG).1
  have hwV := hV.symm.subset hwK
  let i := codeIdx V w
  have hi' : V.idxOf w<V.length := List.idxOf_lt_length_iff.mpr hwV
  rw [physical_and_matching_indices_agree V w] at hi'
  have hi10 : i<10 := hVL ▸ hi'
  have hLabel : label V i=w := label_idx hwV
  have hi0 : i=0 := by
    apply Classical.byContradiction
    intro hn
    have h2 : ([g,j] : List (List Nat))⊆anchorHoleLines H K a w := by
      intro v hv
      have heq : v=g∨v=j := by simpa using hv
      rcases heq with rfl|rfl
      · exact List.mem_filter.mpr ⟨hg,(List.mem_filter.mp hwG).2⟩
      · exact List.mem_filter.mpr ⟨hj,(List.mem_filter.mp hwJ).2⟩
    have hN : ([g,j] : List (List Nat)).Nodup := by simp [hgj]
    have hLen := hN.length_le_of_subset h2
    have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
    have hLoad := common_physical_label_load hK hV hVL hVN hMasks hi10
    rw [hLabel] at hLoad
    change degreeCountOn K w 3=commonTriples.countP (fun t=>t.testBit i) at hLoad
    have hl := (by decide +kernel : ∀ k∈List.range 10,k≠0→commonTriples.countP (fun t=>t.testBit k)≤1)
      i (List.mem_range.mpr hi10) hn
    change 2≤(anchorHoleLines H K a w).length at hLen
    change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
    omega
  rw [hi0] at hLabel
  exact ⟨hLabel.symm ▸ hwG,hLabel.symm ▸ hwJ⟩

theorem common_short_hit_true_bit {d v : Nat} (h : hit v d=true) : d.testBit v=true := by
  apply Bool.eq_true_of_ne_false
  intro hf
  have hz : (d &&& 2^v)=0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : v=k
    · subst k
      simp [hf,Nat.testBit_and]
    · simp [Nat.testBit_and,hk]
  simp [B51Zero.hit,hz] at h
theorem common5533_short_from_physical {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) (h3e : twoHits (clear H Q) e=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    (hCenter : (label V 0)∈physicalHoleList (clear H Q) e) :
    ∃ E∈commonShort,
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
  let E := M.blocks.map (edgeMask V)
  have hRep : represents V M E := represented_by_blocks V M
  have hLen : E.length=3 := by rw [List.length_map,RT_outer_matching_length hH hK hSub hE,h3e]
  have hPair := represented_masks_in_pairs hVL hS hRep
  have hSep := matching_edgeMasks_separate hS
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
  obtain ⟨R,hR,hPerm⟩ := common_short_catalog_complete hLen hPair hAllowed hSep hOut
  exact ⟨R,hR,fun d=>hPerm.mem_iff.trans (hRep d)⟩

theorem actual_common_5533_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h3g : twoHits (clear H Q) g=3) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hUN := hU.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hUL := hU.length_eq.trans hmK
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)
  have hCS : C.support⊆U := fun _ hx=>hU.symm.subset (RT_outer_support_subset hH hK hSub (RT_star_anchor_outer ha hg) hx)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have hCenterU := actual_common_5533_both_hole_center hH ht hm hQ hQ4 ha hg hj hgj h3g h3j hFree hU hMaskU
  obtain ⟨E,hE,hRepC⟩ := common5533_short_from_physical hH ht hm hQ hQ4 ha hg h3g hFree hU hMaskU hCenterU.1
  obtain ⟨R,P,hR,hP,hMove,hSame⟩ := common_short_normalize hE
  let V := reordered U P
  obtain ⟨hVN,hVL,hUV,_⟩ := reorder_ok hUN hUL hP
  have hVU : V⊆U := common_reordered_subset hUL hP
  have hV : V.Perm K.edges := ((List.perm_ext_iff_of_nodup hVN hUN).mpr
    (fun _=>⟨(fun h=>hVU h),(fun h=>hUV h)⟩)).trans hU
  have hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm commonTriples := by
    have hLift : ((triples7 K).map (fun w=>physicalTripleMask w V)) =
        ((triples7 K).map (fun w=>physicalTripleMask w U)).map (commonMoveTripleMask P) := by
      rw [List.map_map]
      exact List.map_congr_left (fun w _=>commonMoveTripleMask_physical w hUN hUL hP)
    rw [hLift]
    exact (hMaskU.map (commonMoveTripleMask P)).trans hMove
  have rC : represents V C R := transport_rep (reorder_rep hUN hUL hP hCS hRepC) hSame
  have hCenterV := actual_common_5533_both_hole_center hH ht hm hQ hQ4 ha hg hj hgj h3g h3j hFree hV hMasks
  obtain ⟨RD,hRD,rD⟩ := common5533_short_from_physical hH ht hm hQ hQ4 ha hj h3j hFree hV hMasks hCenterV.2
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hSub l hl).support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hl hx)
  obtain ⟨A,hA,rA⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha he))
    ((RT_outer_matching_length hH hK hSub _).trans h5e)
  obtain ⟨B,hB,rB⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hf))
    ((RT_outer_matching_length hH hK hSub _).trans h5f)
  have ap {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v)
      {E F : List Nat}
      (hE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (hF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS _) (hS _) hE hF (RT_outer_matching_separated hH ha hu hv hne)
  have hPeriph : B51ThreeCommon.outsideLeafCover R RD=true := by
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
    · exact Bool.or_eq_true_iff.mpr (Or.inl (represented_support_index_hit hVN hiV (hS _) rC hc))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (represented_support_index_hit hVN hiV (hS _) rD hd))
  have hDnum : RD∈common5533Partners R := List.mem_filter.mpr ⟨hRD,Bool.and_eq_true_iff.mpr ⟨ap hg hj hgj rC rD,hPeriph⟩⟩
  have memFull {u : List Nat} (hu : u∈H.star a) (hgu : g≠u) (hju : j≠u)
      {F : List Nat} (hF : F∈matchings 5 (List.range 10))
      (rF : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) F) :
      F∈common5533Full R RD := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hF,Bool.and_eq_true_iff.mpr ⟨actual_common_pair_avoids_triples hH ha hu hV hMasks rF,rfl⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ap hg hu hgu rC rF,ap hj hu hju rD rF⟩,?_⟩⟩
    have h := actual_three_links_no_common_rainbow hH ht hm hQ hQ4 ha hg hj hu
      (by simp [hgj,hgu,hju]) hV hMasks rC rD rF
    simp [h]
  exact common5533_numeric_excluded hR hDnum (memFull he heg.symm hej.symm hA rA)
    (memFull hf hfg.symm hfj.symm hB rB) (ap he hf hef rA rB)
    (actual_three_links_no_common_rainbow hH ht hm hQ hQ4 ha hg he hf
      (by simp [heg.symm,hfg.symm,hef]) hV hMasks rC rA rB)
    (actual_three_links_no_common_rainbow hH ht hm hQ hQ4 ha hj he hf
      (by simp [hej.symm,hfj.symm,hef]) hV hMasks rD rA rB)

#print axioms actual_common_5533_both_hole_center
#print axioms actual_common_5533_checked
end ShanRankNineArithmetic.B51Geometry
