import Loose5443PhysicalGate
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "RT_at_most_one_common" => looseGate20Priv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_star_iff" => looseGate20Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => looseGate20Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_line_info" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "RT_quad_packing_nodup" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_packing_nodup
local notation "RT_quad_packing_disjoint" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_packing_disjoint
local notation "RT_outerPairPts" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outerPairPts
local notation "RT_outer_point_info" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => looseGate20Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_picked_lines_cover_bound" => looseGate20Priv% ShanRankNineArithmetic.B50Common.picked_lines_cover_bound
local notation "RT_quad_erase_packing" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_erase_packing
local notation "RT_quad_stars_nodup" => looseGate20Priv% ShanRankNineArithmetic.B50Common.quad_stars_nodup
local notation "RT_outer_support_subset" => looseGate20Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset



namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
local notation "TM" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "TS" => looseGate20Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "TL" => looseGate20Priv% ShanRankNineArithmetic.B50Common.outer_matching_length
theorem realizations_at_specified_row {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {e j f g : List Nat} (he : e∈outsideLines H K)
    (hj : j∈outsideLines H K) (hf : f∈outsideLines H K) (hg : g∈outsideLines H K)
    (h5 : twoHits K e=5) {V : List (List Nat)} (hV : V.Perm K.edges) (hVL : V.length=10)
    {s u v : Nat} (hcode : looseAuditHoleCodes K V j f g=[s,u,v]) (hrep : [s,u,v] ∈ reps) :
      ∃ A∈matchings 5 (List.range 10), ∃ S∈matchings 3 (domain s),
      ∃ N∈matchings 4 (domain u), ∃ M∈matchings 4 (domain v),
        represents V (TM hH hK hSub e he) A ∧ represents V (TM hH hK hSub j hj) S ∧
        represents V (TM hH hK hSub f hf) N ∧ represents V (TM hH hK hSub g hg) M := by
  have hc : looseAuditLabelSetMask V (physicalHoleList K j)=s ∧
      looseAuditLabelSetMask V (physicalHoleList K f)=u ∧ looseAuditLabelSetMask V (physicalHoleList K g)=v := by
    simpa only [looseAuditHoleCodes,List.cons.injEq,and_true] using hcode
  have hsize := List.all_eq_true.mp representative_domains [s,u,v] hrep
  change ((domain s).length == 6 && (domain u).length == 8 && (domain v).length == 8) = true at hsize
  simp only [Bool.and_eq_true,beq_iff_eq] at hsize
  obtain ⟨A,ha,ra⟩ := physical_enumeration (hV.nodup_iff.mpr hK.2.1) hVL
    (fun x hx=>hV.symm.subset (TS hH hK hSub he hx)) ((TL hH hK hSub he).trans h5)
  obtain ⟨S,hs,rs⟩ := physical_matching_on_domain hH hK hSub hj hV hVL (k:=3) (m:=s) hc.1 hsize.1.1
  obtain ⟨N,hn,rn⟩ := physical_matching_on_domain hH hK hSub hf hV hVL (k:=4) (m:=u) hc.2.1 hsize.1.2
  obtain ⟨M,hm,rm⟩ := physical_matching_on_domain hH hK hSub hg hV hVL (k:=4) (m:=v) hc.2.2 hsize.2
  exact ⟨A,ha,S,hs,N,hn,M,hm,ra,rs,rn,rm⟩

theorem physical_loose_5443_at_checked_row
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (h5e : twoHits (clear H Q) e=5) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose)
    {s u v : Nat} (hcode : looseAuditHoleCodes (clear H Q) U j f g=[s,u,v]) (hrep : [s,u,v]∈reps) (row : checkRow s u v=true) : False := by
  obtain ⟨_,h10,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨A,hA,S,hS,N,hN0,M,hM,rA,rS,rN,rM⟩ :=
    realizations_at_specified_row hH (clear_valid hH Q) (clear_edges_sublist H Q).subset
    (RT_star_anchor_outer ha he) (RT_star_anchor_outer ha hj) (RT_star_anchor_outer ha hf) (RT_star_anchor_outer ha hg)
    h5e hU (hU.length_eq.trans h10) hcode hrep
  have n0 := (List.nodup_cons.mp hN).1
  have n1 := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have n2 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have ej : e≠j := fun eq=>n0 (by simp [eq])
  have ef : e≠f := fun eq=>n0 (by simp [eq])
  have eg : e≠g := fun eq=>n0 (by simp [eq])
  have jf : j≠f := fun eq=>n1 (by simp [eq])
  have jg : j≠g := fun eq=>n1 (by simp [eq])
  have fg : f≠g := fun eq=>n2 (by simp [eq])
  let K := clear H Q
  have sup {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset l hl).support⊆U :=
    fun _ hx => hU.symm.subset (RT_outer_support_subset hH (clear_valid hH Q) (clear_edges_sublist H Q).subset hl hx)
  have ap {a1 a2 : List Nat} (h1 : a1∈H.star a) (h2 : a2∈H.star a) (hn : a1≠a2) {E E' : List Nat}
      (hr : represents U (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset a1 (RT_star_anchor_outer ha h1)) E)
      (hr' : represents U (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset a2 (RT_star_anchor_outer ha h2)) E') :
      looseApart E E'=true := represented_loose_apart (sup _) (sup _) hr hr' (RT_outer_matching_separated hH ha h1 h2 hn)
  have ok {k : Nat} {D : List Nat} {l : List Nat} (hl : l∈H.star a) {E : List Nat} (hE : E∈matchings k D)
      (hr : represents U (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset l (RT_star_anchor_outer ha hl)) E) :
      E∈okMatch k D := List.mem_filter.mpr ⟨hE,actual_loose_pair_avoids_triples_perm hH ha hl hU hMaskU hr⟩
  have cs := List.all_eq_true.mp row S (ok hj hS rS)
  have cn := List.all_eq_true.mp cs N (List.mem_filter.mpr ⟨ok hf hN0 rN,ap hj hf jf rS rN⟩)
  have mx := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hf hg
    (by simp [jf,jg,fg]) hU hMaskU rS rN rM
  have cm := List.all_eq_true.mp cn M (List.mem_filter.mpr ⟨ok hg hM rM,
    by simp [ap hj hg jg rS rM,ap hf hg fg rN rM,mx]⟩)
  have ca := List.all_eq_true.mp cm A (ok he hA rA)
  have mx1 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hf he
    (by simp [jf,ej.symm,ef.symm]) hU hMaskU rS rN rA
  have mx2 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hg he
    (by simp [jg,ej.symm,eg.symm]) hU hMaskU rS rM rA
  have mx3 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hf hg he
    (by simp [fg,ef.symm,eg.symm]) hU hMaskU rN rM rA
  have rain : pinRainbow S N M A=true := by
    simpa only [ap hj he ej.symm rS rA,ap hf he ef.symm rN rA,ap hg he eg.symm rM rA,
      mx1,mx2,mx3,Bool.and_self,Bool.not_true,Bool.false_or] using ca
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha hj hf hg he
    (by simp [jf,jg,ej.symm,fg,ef.symm,eg.symm])
    (pin_rainbow_lift (sup _) (sup _) (sup _) (sup _) rS rN rM rA rain)

#print axioms physical_loose_5443_at_checked_row
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
