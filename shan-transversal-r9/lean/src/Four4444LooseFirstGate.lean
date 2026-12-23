import Loose5443Inert
import Loose5443Fused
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

def split4 (t v : Nat) (S N : List Nat) : Bool :=
  (shortlistM v S N).all (fun M => (shortlistM t S N).all (fun A => pairTest S N A M))
def checkFirst4 (t u v : Nat) (S : List Nat) : Bool :=
  ((okMatch 4 (domain u)).filter (looseApart S)).all (fun N=>split4 t v S N)
def covFirst4 (s : Nat) (basis : List (List Nat)) : Bool :=
  (okMatch 4 (domain s)).all (fun S=>inertPerms.any (fun P=>basis.any (fun T=>sameSet (S.map (remask P)) T)))
theorem physical_loose_4444_at_inert_first
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose)
    {t s u v : Nat} (basis : List (List Nat))
    (htc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) e)=t)
    (hsc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) j)=s)
    (huc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) f)=u)
    (hvc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) g)=v)
    (hdom : (domain t).length=8 ∧ (domain s).length=8 ∧ (domain u).length=8 ∧ (domain v).length=8)
    (small : t<64 ∧ s<64 ∧ u<64 ∧ v<64) (cov : covFirst4 s basis=true)
    (checks : basis.all (checkFirst4 t u v)=true) : False := by
  obtain ⟨_,h10,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let K := clear H Q
  have hK := clear_valid hH Q
  have hSub := (clear_edges_sublist H Q).subset
  have hUL := hU.length_eq.trans h10
  have hn := hU.nodup_iff.mpr hK.2.1
  obtain ⟨S0,hS0,rS0⟩ := physical_matching_on_domain hH hK hSub (RT_star_anchor_outer ha hj)
    hU hUL (k:=4) (m:=s) hsc hdom.2.1
  have ok0 : S0 ∈ okMatch 4 (domain s) := List.mem_filter.mpr ⟨hS0,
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
  have hmove (m : Nat) (hh : m<64) : commonMoveTripleMask P m=m :=
    beq_iff_eq.mp (List.all_eq_true.mp hfix m (List.mem_range.mpr hh))
  have nc (l : List Nat) (m : Nat) (hm0 : m<64)
      (hc : looseAuditLabelSetMask U (physicalHoleList K l)=m) :
      looseAuditLabelSetMask V (physicalHoleList K l)=m := by
    rw [looseAuditLabelSetMask_move _ hn hUL hp,hc,hmove m hm0]
  have htM := reorder_rep hn hUL hp
    (fun x hx=>hU.symm.subset (RT_outer_support_subset hH hK hSub (RT_star_anchor_outer ha hj) hx)) rS0
  have rS : represents V (RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)) T :=
    fun d => ((sameSet_iff.mp heq d).symm).trans (htM d)
  have hVL := hV.length_eq.trans h10
  obtain ⟨A,hA,rA⟩ := physical_matching_on_domain hH hK hSub (RT_star_anchor_outer ha he)
    hV hVL (k:=4) (m:=t) (nc e t small.1 htc) hdom.1
  obtain ⟨N,hN0,rN⟩ := physical_matching_on_domain hH hK hSub (RT_star_anchor_outer ha hf)
    hV hVL (k:=4) (m:=u) (nc f u small.2.2.1 huc) hdom.2.2.1
  obtain ⟨M,hM,rM⟩ := physical_matching_on_domain hH hK hSub (RT_star_anchor_outer ha hg)
    hV hVL (k:=4) (m:=v) (nc g v small.2.2.2 hvc) hdom.2.2.2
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
  have mx1 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hf he
    (by simp [jf,ej.symm,ef.symm]) hV hMaskV rS rN rA
  have mx2 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hj hg he
    (by simp [jg,ej.symm,eg.symm]) hV hMaskV rS rM rA
  have mx3 := actual_three_links_no_loose_rainbow_perm hH ht hm hQ hQ4 ha hf hg he
    (by simp [fg,ef.symm,eg.symm]) hV hMaskV rN rM rA
  have ca := List.all_eq_true.mp cm A (List.mem_filter.mpr ⟨ok he hA rA,
    by simp [ap hj he ej.symm rS rA,ap hf he ef.symm rN rA,mx1]⟩)
  have rain : pinRainbow T N M A=true := by
    simpa only [pairTest,ap hg he eg.symm rM rA,mx2,mx3,Bool.not_true,Bool.false_or] using ca
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha hj hf hg he
    (by simp [jf,jg,ej.symm,fg,ef.symm,eg.symm])
    (pin_rainbow_lift (sup _) (sup _) (sup _) (sup _) rS rN rM rA rain)

#print axioms physical_loose_4444_at_inert_first
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
