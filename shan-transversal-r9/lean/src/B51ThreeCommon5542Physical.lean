import B51ThreeCommon5542Numeric
import B51ThreeLoose5542Physical
set_option autoImplicit false
set_option maxHeartbeats 5000000
macro "b51CommPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_outerMatching" => b51CommPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51CommPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51CommPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51CommPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51CommPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "RT_degree_point_count_identity" => b51CommPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity

local notation "RT_at_most_one_common" => b51CommPriv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => b51CommPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_outer_point_info" => b51CommPriv% ShanRankNineArithmetic.B50Common.outer_point_info

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon

theorem from_common_mask_match
    {K : Hypergraph} {V : List (List Nat)} {t : Nat}
    (hm : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    (ht : t∈commonTriples) :
    ∃ w∈triples7 K,physicalTripleMask w V=t :=
  List.mem_map.mp (hm.symm.subset ht)

theorem actual_three_links_no_common_rainbow
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hN : ([e,f,g] : List (List Nat)).Nodup)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {A B C : List Nat}
    (hA : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) A)
    (hB : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset f (RT_star_anchor_outer ha hf)) B)
    (hC : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset g (RT_star_anchor_outer ha hg)) C) :
    commonRainbowThree A B C=false := by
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
  obtain ⟨w,hw,hmw⟩ := from_common_mask_match hMasks htm
  exact original_26_rainbow_three_and_missed_forbidden hH ht hm hQ hQ4 ha he hf hg hN hx' hy' hz' hw
    (lift_sep hRepP hRepQ hpV hq'.1.2)
    (lift_sep hRepP hRepR hpV hr'.1.2)
    (block_disjoint_from_missed_mask hRepP hpV hmw h.1)
    (lift_sep hRepQ hRepR hqV hr'.2)
    (block_disjoint_from_missed_mask hRepQ hqV hmw hq'.1.1)
    (block_disjoint_from_missed_mask hRepR hrV hmw hr'.1.1)

theorem actual_common_pair_avoids_triples
    {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {A : List Nat}
    (hA : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (RT_star_anchor_outer ha he)) A) :
    A.all commonAllowed=true := by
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
  obtain ⟨w,hw,hwm⟩ := from_common_mask_match hMasks ht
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

theorem common_physical_label_load {K : Hypergraph} (hK : K.Valid)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hLen : V.length=10) (hN : V.Nodup)
    (hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {i : Nat} (hi : i<10) :
    degreeCountOn K (label V i) 3 = commonTriples.countP (fun t=>t.testBit i) := by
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

theorem actual_common_outsider_degree_zero {K : Hypergraph} (hK : K.Valid)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hLen : V.length=10) (hN : V.Nodup)
    (hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm commonTriples)
    {i : Nat} (hi : i∈([7,8,9] : List Nat)) :
    degreeCountOn K (label V i) 3=0 := by
  have hiB := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) i hi
  exact (common_physical_label_load hK hV hLen hN hMasks hiB).trans
    ((by decide +kernel : ∀ k∈([7,8,9] : List Nat),commonTriples.countP (fun t=>t.testBit k)=0) i hi)

theorem actual_common_5542_representatives_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h2j : twoHits (clear H Q) j=2)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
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
  obtain ⟨EC,hEC,rC⟩ := physical_near_enumeration hVN hVL (hS (RT_star_anchor_outer ha hg))
    ((RT_outer_matching_length hH hK hSub _).trans h4g)
  have hOut {l : List Nat} (hl : l∈H.star a) {i : Nat} (hi : i∈([7,8,9] : List Nat)) :
      label V i∈(RT_outerMatching hH hK hSub l (RT_star_anchor_outer ha hl)).support := by
    have hiB := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hiB
    let w := label V i
    have hw : w∈V := label_mem hiV
    have hwK := hV.subset hw
    have hzero := actual_common_outsider_degree_zero hK hV hVL hVN hMasks hi
    apply (outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hl) hwK).mpr
    intro hHole
    have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
    have hmem : l∈anchorHoleLines H K a w := List.mem_filter.mpr ⟨hl,(List.mem_filter.mp hHole).2⟩
    have hpos := List.length_pos_of_mem hmem
    change degreeCountOn K w 3=0 at hzero
    change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
    omega
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have hCcov (i : Nat) (hi : i∈commonReq FD) : label V i∈C.support := by
    have hSplit : i∈([7,8,9] : List Nat) ∨
        (i∈([1,2,3,4,5,6] : List Nat) ∧ FD.any (hit i)=false) := by
      rcases hFD with rfl|rfl
      · exact (by decide +kernel : ∀ k∈commonReq dCenter,k∈([7,8,9] : List Nat) ∨
          (k∈([1,2,3,4,5,6] : List Nat) ∧ dCenter.any (hit k)=false)) i hi
      · exact (by decide +kernel : ∀ k∈commonReq dLeaf,k∈([7,8,9] : List Nat) ∨
          (k∈([1,2,3,4,5,6] : List Nat) ∧ dLeaf.any (hit k)=false)) i hi
    rcases hSplit with hI|⟨hI,hnD⟩
    · exact hOut hg hI
    · have hiB := (by decide : ∀ k∈([1,2,3,4,5,6] : List Nat),k<10) i hI
      have hiV : i<V.length := hVL ▸ hiB
      let w := label V i
      have hw : w∈V := label_mem hiV
      have hwK := hV.subset hw
      have hNotD : w∉D.support := by
        intro hh
        have hr := represented_support_index_hit hVN hiV (hS (RT_star_anchor_outer ha hj)) rFD hh
        rw [hnD] at hr
        contradiction
      apply Classical.byContradiction
      intro hNotC
      have hholeC : w∈physicalHoleList K g := by
        apply Classical.byContradiction
        intro hh
        exact hNotC ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hg) hwK).mpr hh)
      have hholeD : w∈physicalHoleList K j := by
        apply Classical.byContradiction
        intro hh
        exact hNotD ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hj) hwK).mpr hh)
      have hTwo : ([g,j] : List (List Nat))⊆anchorHoleLines H K a w := by
        intro t ht'
        have heq : t=g∨t=j := by simpa using ht'
        rcases heq with rfl|rfl
        · exact List.mem_filter.mpr ⟨hg,(List.mem_filter.mp hholeC).2⟩
        · exact List.mem_filter.mpr ⟨hj,(List.mem_filter.mp hholeD).2⟩
      have hTwoN : ([g,j] : List (List Nat)).Nodup := by simp [hgj]
      have hTwoL := hTwoN.length_le_of_subset hTwo
      have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
      have hl := common_physical_label_load hK hV hVL hVN hMasks hiB
      have hv := (by decide +kernel : ∀ k∈([1,2,3,4,5,6] : List Nat),
        commonTriples.countP (fun t=>t.testBit k)=1) i hI
      rw [hv] at hl
      change degreeCountOn K w 3=1 at hl
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      change 2≤(anchorHoleLines H K a w).length at hTwoL
      omega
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
  have hCnum : EC∈commonNear FD := by
    apply List.mem_filter.mpr
    refine ⟨hEC,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨actual_common_pair_avoids_triples hH ha hg hV hMasks rC,ap hj hg hgj.symm rFD rC⟩,?_⟩⟩
    apply List.all_eq_true.mpr
    intro i hi
    have hiB : i<10 := by
      rcases hFD with rfl|rfl
      · exact (by decide +kernel : ∀ k∈commonReq dCenter,k<10) i hi
      · exact (by decide +kernel : ∀ k∈commonReq dLeaf,k<10) i hi
    exact represented_support_index_hit hVN (hVL ▸ hiB) (hS (RT_star_anchor_outer ha hg)) rC (hCcov i hi)
  exact common5542_representatives_numeric hFD (mem he hej.symm hEA rA) (mem hf hfj.symm hEB rB) hCnum
    (compat hg he hgj.symm hej.symm heg.symm rC rA)
    (compat hg hf hgj.symm hfj.symm hfg.symm rC rB)
    (compat he hf hej.symm hfj.symm hef rA rB)

#print axioms actual_common_5542_representatives_checked

def commonMoveTripleMask (P : List Nat) (t : Nat) : Nat := linkBits ((ends t).map (labelValue P))

theorem physicalTripleMask_lt_two_pow (x : Nat) (V : List (List Nat)) :
    physicalTripleMask x V < 2^V.length := by
  induction V with
  | nil => simp [physicalTripleMask]
  | cons w V ih =>
    simp only [physicalTripleMask,List.length_cons,Nat.pow_succ]
    by_cases h : x∈w
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega

theorem common_reordered_subset {U : List (List Nat)} {P : List Nat}
    (hu : U.length=10) (hp : permOK P=true) : reordered U P⊆U := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  apply label_mem
  rw [hu,←(perm_facts hp).1]
  exact List.idxOf_lt_length_iff.mpr ((perm_facts hp).2.2.1 j (List.mem_range.mp hj))

set_option maxHeartbeats 250000 in
theorem commonMoveTripleMask_physical (x : Nat) {U : List (List Nat)} {P : List Nat}
    (hn : U.Nodup) (hu : U.length=10) (hp : permOK P=true) :
    physicalTripleMask x (reordered U P)=commonMoveTripleMask P (physicalTripleMask x U) := by
  let V := reordered U P
  obtain ⟨hVN,hVL,hUV,hMap⟩ := reorder_ok hn hu hp
  have hVU : V⊆U := common_reordered_subset hu hp
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [commonMoveTripleMask,linkBits_mem]
  constructor
  · intro hj
    have hj10 : j<10 := by
      apply Classical.byContradiction
      intro h
      have hvlen : V.length=10 := hVL
      have hB := physicalTripleMask_lt_two_pow x V
      rw [hvlen] at hB
      have hJ : 10≤j := Nat.le_of_not_gt h
      have hP : 2^10≤2^j := Nat.pow_le_pow_right (by decide : 0<2) hJ
      have hF : (physicalTripleMask x V).testBit j=false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hB hP)
      change (physicalTripleMask x V).testBit j=true at hj
      exact Bool.noConfusion (hF.symm.trans hj)
    have hjV : j<V.length := hVL ▸ hj10
    let w := label V j
    have hwV : w∈V := label_mem hjV
    have hwU := hVU hwV
    have hwj : codeIdx V w=j := idx_label hVN hjV
    let i := codeIdx U w
    have hi' : U.idxOf w<U.length := List.idxOf_lt_length_iff.mpr hwU
    rw [physical_and_matching_indices_agree U w] at hi'
    have hi10 : i<10 := hu ▸ hi'
    have hLabel : labelValue P i=j := (hMap w hwU).symm.trans hwj
    have hwx : x∈w := by
      apply (physicalTripleMask_indexed_label x V hwV).mp
      rw [physical_and_matching_indices_agree,hwj]
      exact hj
    apply List.mem_map.mpr
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi10,?_⟩,hLabel⟩
    have hOld := (physicalTripleMask_indexed_label x U hwU).mpr hwx
    rw [physical_and_matching_indices_agree] at hOld
    exact hOld
  · intro hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hi10,hBit⟩ := List.mem_filter.mp hi
    have hiU : i<U.length := hu ▸ List.mem_range.mp hi10
    let w := label U i
    have hwU : w∈U := label_mem hiU
    have hwV := hUV hwU
    have hwi : codeIdx U w=i := idx_label hn hiU
    have hwm : codeIdx V w=labelValue P i := by
      have hh := hMap w hwU
      change codeIdx V w=labelValue P (codeIdx U w) at hh
      rw [hwi] at hh
      exact hh
    have hwx : x∈w := by
      apply (physicalTripleMask_indexed_label x U hwU).mp
      rw [physical_and_matching_indices_agree,hwi]
      exact hBit
    have hh := (physicalTripleMask_indexed_label x V hwV).mpr hwx
    rwa [physical_and_matching_indices_agree,hwm] at hh

def coversCommonOutside (D : List Nat) : Bool := [7,8,9].all (fun i=>D.any (hit i))
abbrev CommonDRow := List Nat × List Nat × Bool
def commonDRows : List CommonDRow := [([129,768],[0,1,2,3,4,5,6,7,8,9],true),([257,640],[0,1,2,3,4,5,6,8,7,9],true),([513,384],[0,1,2,3,4,5,6,8,9,7],true),([130,768],[0,1,2,3,4,5,6,7,8,9],false),([258,640],[0,1,2,3,4,5,6,8,7,9],false),([514,384],[0,1,2,3,4,5,6,8,9,7],false),([132,768],[0,2,1,3,4,5,6,7,8,9],false),([260,640],[0,2,1,3,4,5,6,8,7,9],false),([516,384],[0,2,1,3,4,5,6,8,9,7],false),([136,768],[0,3,4,1,2,5,6,7,8,9],false),([264,640],[0,3,4,1,2,5,6,8,7,9],false),([520,384],[0,3,4,1,2,5,6,8,9,7],false),([144,768],[0,3,4,2,1,5,6,7,8,9],false),([272,640],[0,3,4,2,1,5,6,8,7,9],false),([528,384],[0,3,4,2,1,5,6,8,9,7],false),([160,768],[0,3,4,5,6,1,2,7,8,9],false),([288,640],[0,3,4,5,6,1,2,8,7,9],false),([544,384],[0,3,4,5,6,1,2,8,9,7],false),([192,768],[0,3,4,5,6,2,1,7,8,9],false),([320,640],[0,3,4,5,6,2,1,8,7,9],false),([576,384],[0,3,4,5,6,2,1,8,9,7],false)]
def commonDTarget (b : Bool) : List Nat := if b then dCenter else dLeaf
def commonDRowOK (r : CommonDRow) : Bool :=
  permOK r.2.1 && decide ((commonTriples.map (commonMoveTripleMask r.2.1)).Perm commonTriples) &&
    sameSet (r.1.map (remask r.2.1)) (commonDTarget r.2.2)

theorem commonD_normalize_masks {p q : Nat} (hp : p∈B51Zero.pairs) (hq : q∈B51Zero.pairs)
    (hs : sep p q=true) (hc : coversCommonOutside [p,q]=true) :
    ∃ R P b, ([p,q] : List Nat).Perm R ∧ permOK P=true ∧
      (commonTriples.map (commonMoveTripleMask P)).Perm commonTriples ∧
      sameSet (R.map (remask P)) (commonDTarget b)=true := by
  have hCheck : B51Zero.pairs.all (fun p=>B51Zero.pairs.all (fun q=>
      !(sep p q && coversCommonOutside [p,q]) ||
        commonDRows.any (fun r=>r.1==[p,q] || r.1==[q,p])))=true := by decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hCheck p hp) q hq
  simp only [hs,hc,Bool.and_self,Bool.not_true,Bool.false_or] at hh
  obtain ⟨⟨R,P,b⟩,hr,hpair⟩ := List.any_eq_true.mp hh
  have hPerm : ([p,q] : List Nat).Perm R := by
    rcases Bool.or_eq_true_iff.mp hpair with h|h
    · exact (List.Perm.of_eq (beq_iff_eq.mp h)).symm
    · exact (List.Perm.swap q p []).trans (List.Perm.of_eq (beq_iff_eq.mp h).symm)
  have cert : commonDRows.all commonDRowOK=true := by decide +kernel
  have hOK := List.all_eq_true.mp cert _ hr
  simp only [commonDRowOK,Bool.and_eq_true,decide_eq_true_eq] at hOK
  exact ⟨R,P,b,hPerm,hOK.1.1,hOK.1.2,hOK.2⟩

#print axioms commonMoveTripleMask_physical
#print axioms commonD_normalize_masks

theorem actual_common_5542_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h2j : twoHits (clear H Q) j=2)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm commonTriples) : False := by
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
  exact actual_common_5542_representatives_checked hH ht hm hQ hQ4 ha he hf hg hj hN h5e h5f h4g h2j
    hFree hW hMasksW hTarget repD

#print axioms actual_common_5542_checked
end ShanRankNineArithmetic.B51Geometry
