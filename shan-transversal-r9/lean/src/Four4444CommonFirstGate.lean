import Four4444ActualRelabel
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



namespace ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck
open LoFaroGeometry B50Common RainbowB49 B51Zero LooseTransport20
def cm : List Nat := [7,25,97]
def looseAllowed (d : Nat) := cm.all (fun t=> (d &&& t) != d)
def looseRainbowThree (A B C : List Nat) : Bool :=
  cm.any (fun t => A.any (fun p=>sep p t &&
    B.any (fun q=>sep q t && sep p q && C.any (fun r=>sep r t && sep p r && sep q r))))

theorem from_common_mask
    {K : Hypergraph} {V : List (List Nat)} {t : Nat}
    (hm : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm cm)
    (ht : t∈cm) :
    ∃ w∈triples7 K,physicalTripleMask w V=t :=
  List.mem_map.mp (hm.symm.subset ht)

theorem no_common_rainbow
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a)
    (hN : ([e,f,g] : List (List Nat)).Nodup)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm cm)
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
  obtain ⟨w,hw,hmw⟩ := from_common_mask hMasks htm
  exact original_26_rainbow_three_and_missed_forbidden hH ht hm hQ hQ4 ha he hf hg hN hx' hy' hz' hw
    (lift_sep hRepP hRepQ hpV hq'.1.2)
    (lift_sep hRepP hRepR hpV hr'.1.2)
    (block_disjoint_from_missed_mask hRepP hpV hmw h.1)
    (lift_sep hRepQ hRepR hqV hr'.2)
    (block_disjoint_from_missed_mask hRepQ hqV hmw hq'.1.1)
    (block_disjoint_from_missed_mask hRepR hrV hmw hr'.1.1)

theorem common_pair_avoids
    {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) (hMasks : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm cm)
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
  obtain ⟨w,hw,hwm⟩ := from_common_mask hMasks ht
  change ((d &&& t) != d)=true
  apply bne_iff_ne.mpr
  intro hEq
  have hUbit : t.testBit (V.idxOf u)=true := by
    rw [looseAudit_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (looseAuditCodeIdx V u)) hEq
    have hb : d.testBit (looseAuditCodeIdx V u)=true := (hRep u huV).mp hup
    change (d &&& t).testBit (looseAuditCodeIdx V u)=d.testBit (looseAuditCodeIdx V u) at h
    rw [Nat.testBit_and,hb,Bool.true_and] at h
    exact h
  have hVbit : t.testBit (V.idxOf v)=true := by
    rw [looseAudit_indices_agree]
    have h := congrArg (fun n : Nat=>n.testBit (looseAuditCodeIdx V v)) hEq
    have hb : d.testBit (looseAuditCodeIdx V v)=true := (hRep v hvV).mp hvp
    change (d &&& t).testBit (looseAuditCodeIdx V v)=d.testBit (looseAuditCodeIdx V v) at h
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


def okMatch (k : Nat) (D : List Nat) : List (List Nat) :=
  (matchings k D).filter (fun L=> L.all looseAllowed)
def shortlistM (v : Nat) (S N : List Nat) :=
  (okMatch 4 (domain v)).filter (fun M=>looseApart S M && looseApart N M && !looseRainbowThree S N M)
def pairTest (S N A M : List Nat) := !looseApart M A || looseRainbowThree S M A || looseRainbowThree N M A || pinRainbow S N M A
def inertPerms : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,6,8,7,9],[0,1,2,3,4,5,6,8,9,7],[0,1,2,3,4,5,6,9,7,8],[0,1,2,3,4,5,6,9,8,7]]
def inertProp (P : List Nat) : Bool := permOK P &&
  decide ((cm.map (commonMoveTripleMask P)).Perm cm) &&
  (List.range 128).all (fun m=> commonMoveTripleMask P m == m)
theorem inertPerms_ok : inertPerms.all inertProp=true := by decide +kernel
def split4 (t v : Nat) (S N : List Nat) : Bool :=
  (shortlistM v S N).all (fun M => (shortlistM t S N).all (fun A => pairTest S N A M))
def checkFirst4 (t u v : Nat) (S : List Nat) : Bool :=
  ((okMatch 4 (domain u)).filter (looseApart S)).all (fun N=>split4 t v S N)
def covFirst4 (s : Nat) (basis : List (List Nat)) : Bool :=
  (okMatch 4 (domain s)).all (fun S=>inertPerms.any (fun P=>basis.any (fun T=>sameSet (S.map (remask P)) T)))
theorem physical_common_4444_at_inert_first
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,j,f,g] : List (List Nat)).Nodup)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm cm)
    {t s u v : Nat} (basis : List (List Nat))
    (htc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) e)=t)
    (hsc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) j)=s)
    (huc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) f)=u)
    (hvc : looseAuditLabelSetMask U (physicalHoleList (clear H Q) g)=v)
    (hdom : (domain t).length=8 ∧ (domain s).length=8 ∧ (domain u).length=8 ∧ (domain v).length=8)
    (small : t<128 ∧ s<128 ∧ u<128 ∧ v<128) (cov : covFirst4 s basis=true)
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
    common_pair_avoids hH ha hj hU hMaskU rS0⟩
  obtain ⟨P,hP,hT⟩ := List.any_eq_true.mp (List.all_eq_true.mp cov S0 ok0)
  obtain ⟨T,hT,heq⟩ := List.any_eq_true.mp hT
  have hgP := List.all_eq_true.mp inertPerms_ok P hP
  change ((permOK P && decide ((cm.map (commonMoveTripleMask P)).Perm cm)) &&
    (List.range 128).all (fun m=>commonMoveTripleMask P m == m))=true at hgP
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hgP
  obtain ⟨⟨hp,hmP⟩,hfix⟩ := hgP
  let V := reordered U P
  obtain ⟨hV,hMaskV⟩ := Four4444.model_relabel hK h10 hU hMaskU hp hmP
  have hmove (m : Nat) (hh : m<128) : commonMoveTripleMask P m=m :=
    beq_iff_eq.mp (List.all_eq_true.mp hfix m (List.mem_range.mpr hh))
  have nc (l : List Nat) (m : Nat) (hm0 : m<128)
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
      E∈okMatch k D := List.mem_filter.mpr ⟨hE,common_pair_avoids hH ha hl hV hMaskV hr⟩
  have cs := List.all_eq_true.mp checks T hT
  have cn := List.all_eq_true.mp cs N (List.mem_filter.mpr ⟨ok hf hN0 rN,ap hj hf jf rS rN⟩)
  have mx := no_common_rainbow hH ht hm hQ hQ4 ha hj hf hg
    (by simp [jf,jg,fg]) hV hMaskV rS rN rM
  have cm := List.all_eq_true.mp cn M (List.mem_filter.mpr ⟨ok hg hM rM,
    by simp [ap hj hg jg rS rM,ap hf hg fg rN rM,mx]⟩)
  have mx1 := no_common_rainbow hH ht hm hQ hQ4 ha hj hf he
    (by simp [jf,ej.symm,ef.symm]) hV hMaskV rS rN rA
  have mx2 := no_common_rainbow hH ht hm hQ hQ4 ha hj hg he
    (by simp [jg,ej.symm,eg.symm]) hV hMaskV rS rM rA
  have mx3 := no_common_rainbow hH ht hm hQ hQ4 ha hf hg he
    (by simp [fg,ef.symm,eg.symm]) hV hMaskV rN rM rA
  have ca := List.all_eq_true.mp cm A (List.mem_filter.mpr ⟨ok he hA rA,
    by simp [ap hj he ej.symm rS rA,ap hf he ef.symm rN rA,mx1]⟩)
  have rain : pinRainbow T N M A=true := by
    simpa only [pairTest,ap hg he eg.symm rM rA,mx2,mx3,Bool.not_true,Bool.false_or] using ca
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha hj hf hg he
    (by simp [jf,jg,ej.symm,fg,ef.symm,eg.symm])
    (pin_rainbow_lift (sup _) (sup _) (sup _) (sup _) rS rN rM rA rain)

#print axioms physical_common_4444_at_inert_first
end ShanRankNineArithmetic.B51Geometry.Four4444CommonCheck
