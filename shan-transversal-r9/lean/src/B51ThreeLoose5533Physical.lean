import B51ThreeLoose5533Numeric
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51ThreeShortPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_at_most_one_common" => b51ThreeShortPriv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => b51ThreeShortPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_outer_point_info" => b51ThreeShortPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => b51ThreeShortPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51ThreeShortPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51ThreeShortPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51ThreeShortPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51ThreeShortPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "RT_degree_point_count_identity" => b51ThreeShortPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose
theorem from_loose_mask_match_perm
    {K : Hypergraph} {V : List (List Nat)} {t : Nat}
    (hm : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm looseTriples)
    (ht : t∈looseTriples) :
    ∃ w∈triples7 K,physicalTripleMask w V=t :=
  List.mem_map.mp (hm.symm.subset ht)

theorem actual_three_links_no_loose_rainbow_perm
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hN : ([e,f,g] : List (List Nat)).Nodup)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm looseTriples)
    {A B C : List Nat}
    (hA : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) A)
    (hB : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset f (RT_star_anchor_outer ha hf)) B)
    (hC : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset g (RT_star_anchor_outer ha hg)) C) :
    looseRainbowThree A B C=false := by
  apply Bool.eq_false_iff.mpr
  intro hR
  obtain ⟨t,htm,h⟩ := List.any_eq_true.mp hR
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp hq'.2
  simp only [Bool.and_eq_true] at hr'
  let K := clear H Q
  let hK := clear_valid hH Q
  let hs := (clear_edges_sublist H Q).subset
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hs l hl).support⊆V := fun _ hx => hV.symm.subset (RT_outer_support_subset hH hK hs hl hx)
  obtain ⟨P,hP,hRepP⟩ := lift_edge (hS _) hA hp
  obtain ⟨R,hR,hRepQ⟩ := lift_edge (hS _) hB hq
  obtain ⟨S,hS',hRepR⟩ := lift_edge (hS _) hC hr
  have hpV : P⊆V := fun _ hx=>hS _ (List.mem_flatMap.mpr ⟨P,hP,hx⟩)
  have hqV : R⊆V := fun _ hx=>hS _ (List.mem_flatMap.mpr ⟨R,hR,hx⟩)
  have hrV : S⊆V := fun _ hx=>hS _ (List.mem_flatMap.mpr ⟨S,hS',hx⟩)
  obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hP
  obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hR
  obtain ⟨z',hz',rfl⟩ := List.mem_map.mp hS'
  obtain ⟨w,hw,hmw⟩ := from_loose_mask_match_perm hMasks htm
  exact original_26_rainbow_three_and_missed_forbidden hH ht hm hQ hQ4 ha he hf hg hN hx' hy' hz' hw
    (lift_sep hRepP hRepQ hpV hq'.1.2)
    (lift_sep hRepP hRepR hpV hr'.1.2)
    (block_disjoint_from_missed_mask hRepP hpV hmw h.1)
    (lift_sep hRepQ hRepR hqV hr'.2)
    (block_disjoint_from_missed_mask hRepQ hqV hmw hq'.1.1)
    (block_disjoint_from_missed_mask hRepR hrV hmw hr'.1.1)

theorem actual_loose_pair_avoids_triples_perm
    {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm looseTriples)
    {A : List Nat}
    (hA : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) A) :
    A.all looseAllowed=true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply List.all_eq_true.mpr
  intro t ht
  let K := clear H Q
  let hK := clear_valid hH Q
  let hSub := (clear_edges_sublist H Q).subset
  let hE := RT_star_anchor_outer ha he
  let M := RT_outerMatching hH hK hSub e hE
  have hS : M.support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hE hx)
  obtain ⟨p,hp,hRep⟩ := lift_edge hS hA hd
  obtain ⟨u,v,heq⟩ := pair_list (M.pair _ hp).1
  have huv : u≠v := by simpa [heq] using (M.pair _ hp).2
  have hup : u∈p := by simp [heq]
  have hvp : v∈p := by simp [heq]
  have huV : u∈V := hS (List.mem_flatMap.mpr ⟨p,hp,hup⟩)
  have hvV : v∈V := hS (List.mem_flatMap.mpr ⟨p,hp,hvp⟩)
  obtain ⟨w,hw,hwm⟩ := from_loose_mask_match_perm hMasks ht
  change ((d &&& t) != d)=true
  apply bne_iff_ne.mpr
  intro hEq
  have hUbit : t.testBit (V.idxOf u)=true := by
    rw [physical_and_matching_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (codeIdx V u)) hEq
    have hb : d.testBit (codeIdx V u)=true := (hRep u huV).mp hup
    change (d &&& t).testBit (codeIdx V u)=d.testBit (codeIdx V u) at h
    rw [Nat.testBit_and,hb,Bool.true_and] at h
    exact h
  have hVbit : t.testBit (V.idxOf v)=true := by
    rw [physical_and_matching_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (codeIdx V v)) hEq
    have hb : d.testBit (codeIdx V v)=true := (hRep v hvV).mp hvp
    change (d &&& t).testBit (codeIdx V v)=d.testBit (codeIdx V v) at h
    rw [Nat.testBit_and,hb,Bool.true_and] at h
    exact h
  have hwu := (physicalTripleMask_indexed_label w V huV).mp (hwm.symm ▸ hUbit)
  have hwv := (physicalTripleMask_indexed_label w V hvV).mp (hwm.symm ▸ hVbit)
  obtain ⟨b,hbp,rfl⟩ := List.mem_map.mp hp
  have heqBW : b=w := RT_at_most_one_common hK (hV.subset huV) (hV.subset hvV) huv
    ((RT_star_iff).mp hup).2 hwu ((RT_star_iff).mp hvp).2 hwv
  have hb2 : K.degree b=2 := ((RT_outer_point_info).mp hbp).2
  have hw3 : K.degree w=3 := (mem_triples7.mp hw).2
  rw [heqBW,hw3] at hb2
  contradiction

theorem loose_physical_label_load_perm {K : Hypergraph} (hK : K.Valid)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hLen : V.length=10) (hN : V.Nodup)
    (hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm looseTriples)
    {i : Nat} (hi : i<10) :
    degreeCountOn K (label V i) 3 = looseTriples.countP (fun t=>t.testBit i) := by
  have hiV : i<V.length := hLen ▸ hi
  have hw := label_mem (U:=V) hiV
  have hI : V.idxOf (label V i)=i := (physical_and_matching_indices_agree V _).trans (idx_label hN hiV)
  rw [RT_degree_point_count_identity hK hK (fun _ h=>h) 3 (by decide) (hV.subset hw)]
  change (triples7 K).countP (fun p=>decide (p∈label V i))=_
  rw [←hMasks.countP_eq (fun t=>t.testBit i),List.countP_map]
  apply List.countP_congr
  intro p _
  have hh := physicalTripleMask_indexed_label p V hw
  rw [hI] at hh
  simpa only [Function.comp_def,decide_eq_true_eq] using hh.symm


theorem loose5533_short_from_physical {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) (h3e : twoHits (clear H Q) e=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm looseTriples) :
    ∃ E∈looseShort,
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
  have hAllowed := actual_loose_pair_avoids_triples_perm hH ha he hV hMasks hRep
  have hOut : looseShortCover E=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hiB := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hiB
    let w := label V i
    have hwK : w∈K.edges := hV.subset (label_mem hiV)
    have hLoad := loose_physical_label_load_perm hK hV hVL hVN hMasks hiB
    have h0 := (by decide +kernel : ∀ k∈([6,7,8,9] : List Nat),looseTriples.countP (fun t=>t.testBit k)=0) i hi
    have hSupp : w∈M.support := by
      apply (outer_support_iff_not_physical_hole hH hK hSub hE hwK).mpr
      intro hHole
      have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
      have hMem : e∈anchorHoleLines H K a w := List.mem_filter.mpr ⟨he,(List.mem_filter.mp hHole).2⟩
      have hPos := List.length_pos_of_mem hMem
      change degreeCountOn K w 3=looseTriples.countP (fun t=>t.testBit i) at hLoad
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      omega
    exact represented_support_index_hit hVN hiV hS hRep hSupp
  obtain ⟨R,hR,hPerm⟩ := loose_short_catalog_complete hLen hPair hAllowed hSep hOut
  exact ⟨R,hR,fun d=>hPerm.mem_iff.trans (hRep d)⟩

theorem actual_loose_5533_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h3g : twoHits (clear H Q) g=3) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm looseTriples) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hUN := hU.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hUL := hU.length_eq.trans hmK
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)
  have hCS : C.support⊆U := fun _ hx=>hU.symm.subset (RT_outer_support_subset hH hK hSub (RT_star_anchor_outer ha hg) hx)
  obtain ⟨E,hE,hRepC⟩ := loose5533_short_from_physical hH ht hm hQ hQ4 ha hg h3g hFree hU hMaskU
  obtain ⟨R,P,hR,hP,hMove,hSame⟩ := loose_short_normalize hE
  let V := reordered U P
  obtain ⟨hVN,hVL,hUV,_⟩ := reorder_ok hUN hUL hP
  have hVU : V⊆U := common_reordered_subset hUL hP
  have hV : V.Perm K.edges := ((List.perm_ext_iff_of_nodup hVN hUN).mpr
    (fun _=>⟨(fun h=>hVU h),(fun h=>hUV h)⟩)).trans hU
  have hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm looseTriples := by
    have hLift : ((triples7 K).map (fun w=>physicalTripleMask w V)) =
        ((triples7 K).map (fun w=>physicalTripleMask w U)).map (commonMoveTripleMask P) := by
      rw [List.map_map]
      exact List.map_congr_left (fun w _=>commonMoveTripleMask_physical w hUN hUL hP)
    rw [hLift]
    exact (hMaskU.map (commonMoveTripleMask P)).trans hMove
  have rC : represents V C R := transport_rep (reorder_rep hUN hUL hP hCS hRepC) hSame
  obtain ⟨RD,hRD,rD⟩ := loose5533_short_from_physical hH ht hm hQ hQ4 ha hj h3j hFree hV hMasks
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hSub l hl).support⊆V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hl hx)
  obtain ⟨A,hA,rA⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha he))
    ((RT_outer_matching_length hH hK hSub _).trans h5e)
  obtain ⟨B,hB,rB⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hf))
    ((RT_outer_matching_length hH hK hSub _).trans h5f)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have ap {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v)
      {E F : List Nat}
      (hE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (hF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS _) (hS _) hE hF (RT_outer_matching_separated hH ha hu hv hne)
  have hPeriph : outsideLeafCover R RD=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hiB := (by decide : ∀ k∈([2,4,5] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hiB
    let w := label V i
    have hwK : w∈K.edges := hV.subset (label_mem hiV)
    have hLoad := loose_physical_label_load_perm hK hV hVL hVN hMasks hiB
    have h1 := (by decide +kernel : ∀ k∈([2,4,5] : List Nat),looseTriples.countP (fun t=>t.testBit k)=1) i hi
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
      change degreeCountOn K w 3=looseTriples.countP (fun t=>t.testBit i) at hLoad
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      change 2≤(anchorHoleLines H K a w).length at hTwoL
      omega
    rcases hCD with hc|hd
    · exact Bool.or_eq_true_iff.mpr (Or.inl (represented_support_index_hit hVN hiV (hS _) rC hc))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (represented_support_index_hit hVN hiV (hS _) rD hd))
  have hDnum : RD∈loose5533Partners R := List.mem_filter.mpr ⟨hRD,Bool.and_eq_true_iff.mpr ⟨ap hg hj hgj rC rD,hPeriph⟩⟩
  have memFull {u : List Nat} (hu : u∈H.star a) (hgu : g≠u) (hju : j≠u)
      {F : List Nat} (hF : F∈matchings 5 (List.range 10))
      (rF : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) F) :
      F∈loose5533Full R RD := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hF,actual_loose_pair_avoids_triples_perm hH ha hu hV hMasks rF⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ap hg hu hgu rC rF,ap hj hu hju rD rF⟩,?_⟩⟩
    have h := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hg hj hu
      (by simp [hgj,hgu,hju]) hV hMasks rC rD rF
    simp [h]
  exact loose5533_numeric_excluded hR hDnum (memFull he heg.symm hej.symm hA rA)
    (memFull hf hfg.symm hfj.symm hB rB) (ap he hf hef rA rB)
    (actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hg he hf
      (by simp [heg.symm,hfg.symm,hef]) hV hMasks rC rA rB)
    (actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj he hf
      (by simp [hej.symm,hfj.symm,hef]) hV hMasks rD rA rB)

#print axioms actual_loose_5533_checked
end ShanRankNineArithmetic.B51Geometry
