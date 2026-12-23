import B51ThreeLoose5543Numeric
import B51ThreeCommon5444PhysicalCore
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51ThreeLoose5543Priv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "NH_at_most_one_common" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.at_most_one_common
local notation "NH_star_iff" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "NH_outer_point_info" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "NH_outerMatching" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "NH_outer_matching_length" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "NH_star_anchor_outer" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "NH_outer_matching_separated" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "NH_outer_support_subset" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "NH_degree_point_count_identity" => b51ThreeLoose5543Priv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose
theorem loose5543_near_from_physical {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) (h4e : twoHits (clear H Q) e=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm looseTriples) :
    ∃ E∈nh5543Near,
      represents V (NH_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (NH_star_anchor_outer ha he)) E := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let hE := NH_star_anchor_outer ha he
  let M := NH_outerMatching hH hK hSub e hE
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  have hS : M.support⊆V := fun _ hx=>hV.symm.subset (NH_outer_support_subset hH hK hSub hE hx)
  obtain ⟨E,hEnear,hRep⟩ := physical_near_enumeration hVN hVL hS
    ((NH_outer_matching_length hH hK hSub hE).trans h4e)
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
  exact ⟨E,List.mem_filter.mpr ⟨hEnear,Bool.and_eq_true_iff.mpr ⟨hAllowed,hOut⟩⟩,hRep⟩

theorem loose5543_relabel
    {K : Hypergraph} (hK : K.Valid) (hKm : K.edges.length=10)
    {U : List (List Nat)} (hU : U.Perm K.edges)
    (hMask : ((triples7 K).map (fun w=>physicalTripleMask w U)).Perm looseTriples)
    {P : List Nat} (hP : permOK P=true)
    (hMove : ((looseTriples.map (commonMoveTripleMask P)).Perm looseTriples)) :
    (reordered U P).Perm K.edges ∧
      ((triples7 K).map (fun w=>physicalTripleMask w (reordered U P))).Perm looseTriples := by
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
  change ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm looseTriples
  rw [hLift]
  exact (hMask.map (commonMoveTripleMask P)).trans hMove


theorem actual_loose_5543_no_common_hole_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm looseTriples)
    (hNo : ¬∃ w, w∈physicalHoleList (clear H Q) g ∧ w∈physicalHoleList (clear H Q) j) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  change K.edges.length=10 at hmK
  let A := NH_outerMatching hH hK hSub e (NH_star_anchor_outer ha he)
  let B := NH_outerMatching hH hK hSub f (NH_star_anchor_outer ha hf)
  let C := NH_outerMatching hH hK hSub j (NH_star_anchor_outer ha hj)
  let D := NH_outerMatching hH hK hSub g (NH_star_anchor_outer ha hg)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have hS {V : List (List Nat)} (hV : V.Perm K.edges) {l : List Nat} (hl : l∈outsideLines H K) :
      (NH_outerMatching hH hK hSub l hl).support⊆V :=
    fun _ hx=>hV.symm.subset (NH_outer_support_subset hH hK hSub hl hx)
  have nice {V : List (List Nat)} (hV : V.Perm K.edges) :
      V.Nodup ∧ V.length=10 := ⟨hV.nodup_iff.mpr hK.2.1,hV.length_eq.trans hmK⟩
  have ap {V : List (List Nat)} (hV : V.Perm K.edges) {u v : List Nat}
      (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) {E F : List Nat}
      (hE : represents V (NH_outerMatching hH hK hSub u (NH_star_anchor_outer ha hu)) E)
      (hF : represents V (NH_outerMatching hH hK hSub v (NH_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS hV _) (hS hV _) hE hF (NH_outer_matching_separated hH ha hu hv hne)
  obtain ⟨C0,hC0,rC0⟩ := loose5533_short_from_physical hH ht hm hQ hQ4 ha hj h3j hFree hU hMaskU
  obtain ⟨CR,P,hCR,hP,hMove,hSame⟩ := loose_short_normalize hC0
  let V := reordered U P
  obtain ⟨hV,hMaskV⟩ := loose5543_relabel hK hmK hU hMaskU hP hMove
  have rCV : represents V C CR :=
    transport_rep (reorder_rep (nice hU).1 (nice hU).2 hP (hS hU _) rC0) hSame
  obtain ⟨D0,hD0,rD0⟩ := loose5543_near_from_physical hH ht hm hQ hQ4 ha hg h4g hFree hV hMaskV
  have hCov : nh5543Covers CR D0=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hiV : i<V.length := (nice hV).2 ▸ List.mem_range.mp hi
    let w := label V i
    have hwK : w∈K.edges := hV.subset (label_mem hiV)
    have hCD : w∈C.support∨w∈D.support := by
      apply Classical.byContradiction
      intro hNone
      have hC' : w∈physicalHoleList K j := by
        apply Classical.byContradiction
        intro hh
        exact hNone (Or.inl ((outer_support_iff_not_physical_hole hH hK hSub (NH_star_anchor_outer ha hj) hwK).mpr hh))
      have hD' : w∈physicalHoleList K g := by
        apply Classical.byContradiction
        intro hh
        exact hNone (Or.inr ((outer_support_iff_not_physical_hole hH hK hSub (NH_star_anchor_outer ha hg) hwK).mpr hh))
      exact hNo ⟨w,hD',hC'⟩
    rcases hCD with hc|hd
    · exact Bool.or_eq_true_iff.mpr (Or.inl (represented_support_index_hit (nice hV).1 hiV (hS hV _) rCV hc))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (represented_support_index_hit (nice hV).1 hiV (hS hV _) rD0 hd))
  have hDP : D0∈nh5543Partners CR :=
    List.mem_filter.mpr ⟨hD0,Bool.and_eq_true_iff.mpr ⟨ap hV hj hg hgj.symm rCV rD0,hCov⟩⟩
  obtain ⟨DR,P',hDR,hP',hMove',hSameC,hSameD⟩ := nh5543_partner_normalize hCR hDP
  let X := reordered V P'
  obtain ⟨hX,hMaskX⟩ := loose5543_relabel hK hmK hV hMaskV hP' hMove'
  have rC : represents X C CR :=
    transport_rep (reorder_rep (nice hV).1 (nice hV).2 hP' (hS hV _) rCV) hSameC
  have rD : represents X D DR :=
    transport_rep (reorder_rep (nice hV).1 (nice hV).2 hP' (hS hV _) rD0) hSameD
  obtain ⟨AR,hAR,rA⟩ := physical_enumeration (nice hX).1 (nice hX).2 (hS hX (NH_star_anchor_outer ha he))
    ((NH_outer_matching_length hH hK hSub _).trans h5e)
  obtain ⟨BR,hBR,rB⟩ := physical_enumeration (nice hX).1 (nice hX).2 (hS hX (NH_star_anchor_outer ha hf))
    ((NH_outer_matching_length hH hK hSub _).trans h5f)
  have no3 {u v w : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hw : w∈H.star a)
      (hn : ([u,v,w] : List (List Nat)).Nodup) {E F G : List Nat}
      (hE : represents X (NH_outerMatching hH hK hSub u (NH_star_anchor_outer ha hu)) E)
      (hF : represents X (NH_outerMatching hH hK hSub v (NH_star_anchor_outer ha hv)) F)
      (hG : represents X (NH_outerMatching hH hK hSub w (NH_star_anchor_outer ha hw)) G) :
      looseRainbowThree E F G=false :=
    actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hu hv hw hn hX hMaskX hE hF hG
  have memFull {u : List Nat} (hu : u∈H.star a) (hgu : g≠u) (hju : j≠u)
      {F : List Nat} (hF : F∈matchings 5 (List.range 10))
      (rF : represents X (NH_outerMatching hH hK hSub u (NH_star_anchor_outer ha hu)) F) :
      F∈loose5533Full CR DR := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hF,actual_loose_pair_avoids_triples_perm hH ha hu hX hMaskX rF⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ap hX hj hu hju rC rF,ap hX hg hu hgu rD rF⟩,?_⟩⟩
    simp [no3 hj hg hu (by simp [hgj.symm,hgu,hju]) rC rD rF]
  have hR := nh5543_normalized_rainbow hCR hDR (memFull he heg.symm hej.symm hAR rA)
    (memFull hf hfg.symm hfj.symm hBR rB) (ap hX he hf hef rA rB)
    (no3 hj he hf (by simp [hej.symm,hfj.symm,hef]) rC rA rB)
    (no3 hg he hf (by simp [heg.symm,hfg.symm,hef]) rD rA rB)
  have hNN : ([e,f,j,g] : List (List Nat)).Nodup := by simp [hef,heg,hej,hfg,hfj,hgj.symm]
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hj hg hNN
    (pin_rainbow_lift (hS hX _) (hS hX _) (hS hX _) (hS hX _) rA rB rC rD hR)

#print axioms loose5543_near_from_physical
#print axioms actual_loose_5543_no_common_hole_checked
end ShanRankNineArithmetic.B51Geometry
