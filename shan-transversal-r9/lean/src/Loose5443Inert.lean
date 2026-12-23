import Loose5443AtRow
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

def ip0 : List Nat := [0,1,2,3,4,5,6,7,8,9]
def ip1 : List Nat := [0,1,2,3,4,5,6,7,9,8]
def ip2 : List Nat := [0,1,2,3,4,5,6,8,7,9]
def ip3 : List Nat := [0,1,2,3,4,5,6,8,9,7]
def ip4 : List Nat := [0,1,2,3,4,5,6,9,7,8]
def ip5 : List Nat := [0,1,2,3,4,5,6,9,8,7]
def ip6 : List Nat := [0,1,2,3,4,5,7,6,8,9]
def ip7 : List Nat := [0,1,2,3,4,5,7,6,9,8]
def ip8 : List Nat := [0,1,2,3,4,5,7,8,6,9]
def ip9 : List Nat := [0,1,2,3,4,5,7,8,9,6]
def ip10 : List Nat := [0,1,2,3,4,5,7,9,6,8]
def ip11 : List Nat := [0,1,2,3,4,5,7,9,8,6]
def ip12 : List Nat := [0,1,2,3,4,5,8,6,7,9]
def ip13 : List Nat := [0,1,2,3,4,5,8,6,9,7]
def ip14 : List Nat := [0,1,2,3,4,5,8,7,6,9]
def ip15 : List Nat := [0,1,2,3,4,5,8,7,9,6]
def ip16 : List Nat := [0,1,2,3,4,5,8,9,6,7]
def ip17 : List Nat := [0,1,2,3,4,5,8,9,7,6]
def ip18 : List Nat := [0,1,2,3,4,5,9,6,7,8]
def ip19 : List Nat := [0,1,2,3,4,5,9,6,8,7]
def ip20 : List Nat := [0,1,2,3,4,5,9,7,6,8]
def ip21 : List Nat := [0,1,2,3,4,5,9,7,8,6]
def ip22 : List Nat := [0,1,2,3,4,5,9,8,6,7]
def ip23 : List Nat := [0,1,2,3,4,5,9,8,7,6]
def inertPerms : List (List Nat) := [ip0,ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8,ip9,ip10,ip11,ip12,ip13,ip14,ip15,ip16,ip17,ip18,ip19,ip20,ip21,ip22,ip23]
def inertProp (P : List Nat) : Bool := permOK P &&
  decide ((loose.map (commonMoveTripleMask P)).Perm loose) &&
  (List.range 64).all (fun m => commonMoveTripleMask P m == m)
private theorem hIp0 : inertProp ip0 = true := by decide +kernel
private theorem hIp1 : inertProp ip1 = true := by decide +kernel
private theorem hIp2 : inertProp ip2 = true := by decide +kernel
private theorem hIp3 : inertProp ip3 = true := by decide +kernel
private theorem hIp4 : inertProp ip4 = true := by decide +kernel
private theorem hIp5 : inertProp ip5 = true := by decide +kernel
private theorem hIp6 : inertProp ip6 = true := by decide +kernel
private theorem hIp7 : inertProp ip7 = true := by decide +kernel
private theorem hIp8 : inertProp ip8 = true := by decide +kernel
private theorem hIp9 : inertProp ip9 = true := by decide +kernel
private theorem hIp10 : inertProp ip10 = true := by decide +kernel
private theorem hIp11 : inertProp ip11 = true := by decide +kernel
private theorem hIp12 : inertProp ip12 = true := by decide +kernel
private theorem hIp13 : inertProp ip13 = true := by decide +kernel
private theorem hIp14 : inertProp ip14 = true := by decide +kernel
private theorem hIp15 : inertProp ip15 = true := by decide +kernel
private theorem hIp16 : inertProp ip16 = true := by decide +kernel
private theorem hIp17 : inertProp ip17 = true := by decide +kernel
private theorem hIp18 : inertProp ip18 = true := by decide +kernel
private theorem hIp19 : inertProp ip19 = true := by decide +kernel
private theorem hIp20 : inertProp ip20 = true := by decide +kernel
private theorem hIp21 : inertProp ip21 = true := by decide +kernel
private theorem hIp22 : inertProp ip22 = true := by decide +kernel
private theorem hIp23 : inertProp ip23 = true := by decide +kernel
theorem inertPerms_ok : inertPerms.all inertProp = true := by
  simp only [inertPerms,List.all_cons,List.all_nil,hIp0,hIp1,hIp2,hIp3,hIp4,hIp5,hIp6,hIp7,hIp8,hIp9,hIp10,hIp11,hIp12,hIp13,hIp14,hIp15,hIp16,hIp17,hIp18,hIp19,hIp20,hIp21,hIp22,hIp23,Bool.and_self]
def inertBasis : Nat → List (List Nat)
  | 15 => [[48,192,768],[80,160,768]]
  | 23 => [[72,160,768]]
  | 30 => [[33,192,768],[65,160,768]]
  | 53 => [[66,136,768]]
  | _ => []

def inertCovered (s : Nat) : Bool :=
  (okMatch 3 (domain s)).all (fun S => inertPerms.any (fun P =>
    (inertBasis s).any (fun T => sameSet (S.map (remask P)) T)))

theorem cover15 : inertCovered 15=true := by decide +kernel
theorem cover23 : inertCovered 23=true := by decide +kernel
theorem cover30 : inertCovered 30=true := by decide +kernel
theorem cover53 : inertCovered 53=true := by decide +kernel

theorem physical_loose_5443_at_inert_short
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (h5e : twoHits (clear H Q) e=5) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose)
    {s u v : Nat} (hcode : looseAuditHoleCodes (clear H Q) U j f g=[s,u,v]) (hrep : [s,u,v]∈reps) (small : s<64 ∧ u<64 ∧ v<64) (cov : inertCovered s=true) (checks : (inertBasis s).all (checkS u v)=true) : False := by
  obtain ⟨_,h10,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let K := clear H Q
  have hK := clear_valid hH Q
  have hSub := (clear_edges_sublist H Q).subset
  have hUL := hU.length_eq.trans h10
  have hn := hU.nodup_iff.mpr hK.2.1
  obtain ⟨_,_,S0,hS0,_,_,_,_,_,rS0,_,_⟩ := realizations_at_specified_row hH hK hSub
    (RT_star_anchor_outer ha he) (RT_star_anchor_outer ha hj) (RT_star_anchor_outer ha hf) (RT_star_anchor_outer ha hg)
    h5e hU hUL hcode hrep
  have ok0 : S0 ∈ okMatch 3 (domain s) := List.mem_filter.mpr ⟨hS0,
    actual_loose_pair_avoids_triples_perm hH ha hj hU hMaskU rS0⟩
  obtain ⟨P,hP,hT⟩ := List.any_eq_true.mp (List.all_eq_true.mp cov S0 ok0)
  obtain ⟨T,hT,heq⟩ := List.any_eq_true.mp hT
  have hgP := List.all_eq_true.mp inertPerms_ok P hP
  change ((permOK P && decide ((loose.map (commonMoveTripleMask P)).Perm loose)) &&
    (List.range 64).all (fun m=>commonMoveTripleMask P m == m))=true at hgP
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hgP
  obtain ⟨⟨hp,hmP⟩,hfix⟩ := hgP
  let V := reordered U P
  obtain ⟨hV,hMaskV⟩ := loose5543_relabel hK h10 hU hMaskU hp hmP
  have hc : looseAuditLabelSetMask U (physicalHoleList K j)=s ∧
      looseAuditLabelSetMask U (physicalHoleList K f)=u ∧ looseAuditLabelSetMask U (physicalHoleList K g)=v := by
    simpa only [looseAuditHoleCodes,List.cons.injEq,and_true] using hcode
  have hmove (m : Nat) (hh : m<64) : commonMoveTripleMask P m=m :=
    beq_iff_eq.mp (List.all_eq_true.mp hfix m (List.mem_range.mpr hh))
  have hcV : looseAuditHoleCodes K V j f g=[s,u,v] := by
    simp only [V,looseAuditHoleCodes,looseAuditLabelSetMask_move _ hn hUL hp,
      hc.1,hc.2.1,hc.2.2,hmove _ small.1,hmove _ small.2.1,hmove _ small.2.2]
  have htM := reorder_rep hn hUL hp
    (fun x hx=>hU.symm.subset (RT_outer_support_subset hH hK hSub (RT_star_anchor_outer ha hj) hx)) rS0
  have rS : represents V (RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)) T :=
    fun d => ((sameSet_iff.mp heq d).symm).trans (htM d)
  obtain ⟨A,hA,_,_,N,hN0,M,hM,rA,_,rN,rM⟩ := realizations_at_specified_row hH hK hSub
    (RT_star_anchor_outer ha he) (RT_star_anchor_outer ha hj) (RT_star_anchor_outer ha hf) (RT_star_anchor_outer ha hg)
    h5e hV (hV.length_eq.trans h10) hcV hrep
  have n0 := (List.nodup_cons.mp hN).1
  have n1 := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have n2 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have ej : e≠j := fun eq=>n0 (by simp [eq])
  have ef : e≠f := fun eq=>n0 (by simp [eq])
  have eg : e≠g := fun eq=>n0 (by simp [eq])
  have jf : j≠f := fun eq=>n1 (by simp [eq])
  have jg : j≠g := fun eq=>n1 (by simp [eq])
  have fg : f≠g := fun eq=>n2 (by simp [eq])
  have sup {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset l hl).support⊆V :=
    fun _ hx => hV.symm.subset (RT_outer_support_subset hH (clear_valid hH Q) (clear_edges_sublist H Q).subset hl hx)
  have ap {a1 a2 : List Nat} (h1 : a1∈H.star a) (h2 : a2∈H.star a) (hn : a1≠a2) {E E' : List Nat}
      (hr : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset a1 (RT_star_anchor_outer ha h1)) E)
      (hr' : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset a2 (RT_star_anchor_outer ha h2)) E') :
      looseApart E E'=true := represented_loose_apart (sup _) (sup _) hr hr' (RT_outer_matching_separated hH ha h1 h2 hn)
  have ok {k : Nat} {D : List Nat} {l : List Nat} (hl : l∈H.star a) {E : List Nat} (hE : E∈matchings k D)
      (hr : represents V (RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset l (RT_star_anchor_outer ha hl)) E) :
      E∈okMatch k D := List.mem_filter.mpr ⟨hE,actual_loose_pair_avoids_triples_perm hH ha hl hV hMaskV hr⟩
  have cs := List.all_eq_true.mp checks T hT
  have cn := List.all_eq_true.mp cs N (List.mem_filter.mpr ⟨ok hf hN0 rN,ap hj hf jf rS rN⟩)
  have mx := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hf hg
    (by simp [jf,jg,fg]) hV hMaskV rS rN rM
  have cm := List.all_eq_true.mp cn M (List.mem_filter.mpr ⟨ok hg hM rM,
    by simp [ap hj hg jg rS rM,ap hf hg fg rN rM,mx]⟩)
  have ca := List.all_eq_true.mp cm A (ok he hA rA)
  have mx1 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hf he
    (by simp [jf,ej.symm,ef.symm]) hV hMaskV rS rN rA
  have mx2 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hg he
    (by simp [jg,ej.symm,eg.symm]) hV hMaskV rS rM rA
  have mx3 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hf hg he
    (by simp [fg,ef.symm,eg.symm]) hV hMaskV rN rM rA
  have rain : pinRainbow T N M A=true := by
    simpa only [ap hj he ej.symm rS rA,ap hf he ef.symm rN rA,ap hg he eg.symm rM rA,
      mx1,mx2,mx3,Bool.and_self,Bool.not_true,Bool.false_or] using ca
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha hj hf hg he
    (by simp [jf,jg,ej.symm,fg,ef.symm,eg.symm])
    (pin_rainbow_lift (sup _) (sup _) (sup _) (sup _) rS rN rM rA rain)

#print axioms physical_loose_5443_at_inert_short
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
