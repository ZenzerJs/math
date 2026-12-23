import Loose5443PhysicalBridge
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero
open OML.Loose5443
def commonMoveTripleMask (P : List Nat) (t : Nat) : Nat := looseAuditBits ((ends t).map (labelValue P))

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
  rw [commonMoveTripleMask,looseAuditBits_mem]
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
    have hwj : looseAuditCodeIdx V w=j := idx_label hVN hjV
    let i := looseAuditCodeIdx U w
    have hi' : U.idxOf w<U.length := List.idxOf_lt_length_iff.mpr hwU
    rw [looseAudit_indices_agree U w] at hi'
    have hi10 : i<10 := hu ▸ hi'
    have hLabel : labelValue P i=j := (hMap w hwU).symm.trans hwj
    have hwx : x∈w := by
      apply (physicalTripleMask_indexed_label x V hwV).mp
      rw [looseAudit_indices_agree,hwj]
      exact hj
    apply List.mem_map.mpr
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi10,?_⟩,hLabel⟩
    have hOld := (physicalTripleMask_indexed_label x U hwU).mpr hwx
    rw [looseAudit_indices_agree] at hOld
    exact hOld
  · intro hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hi10,hBit⟩ := List.mem_filter.mp hi
    have hiU : i<U.length := hu ▸ List.mem_range.mp hi10
    let w := label U i
    have hwU : w∈U := label_mem hiU
    have hwV := hUV hwU
    have hwi : looseAuditCodeIdx U w=i := idx_label hn hiU
    have hwm : looseAuditCodeIdx V w=labelValue P i := by
      have hh := hMap w hwU
      change looseAuditCodeIdx V w=labelValue P (looseAuditCodeIdx U w) at hh
      rw [hwi] at hh
      exact hh
    have hwx : x∈w := by
      apply (physicalTripleMask_indexed_label x U hwU).mp
      rw [looseAudit_indices_agree,hwi]
      exact hBit
    have hh := (physicalTripleMask_indexed_label x V hwV).mpr hwx
    rwa [looseAudit_indices_agree,hwm] at hh

theorem looseAuditLabelSetMask_move (W : List (List Nat)) {U : List (List Nat)} {P : List Nat}
    (hUN : U.Nodup) (hUL : U.length=10) (hP : permOK P=true) :
    looseAuditLabelSetMask (reordered U P) W=commonMoveTripleMask P (looseAuditLabelSetMask U W) := by
  let V := reordered U P
  obtain ⟨hVN,hVL,hUV,hI⟩ := reorder_ok hUN hUL hP
  have hVU : V⊆U := common_reordered_subset hUL hP
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [looseAuditLabelSetMask_bit,commonMoveTripleMask,looseAuditBits_mem]
  constructor
  · intro ⟨hj,hw⟩
    let w := label V j
    have hjV : j<V.length := hVL ▸ hj
    have hwV : w∈V := label_mem hjV
    have hwU := hVU hwV
    let i := looseAuditCodeIdx U w
    have hiU : U.idxOf w<U.length := List.idxOf_lt_length_iff.mpr hwU
    rw [looseAudit_indices_agree U w] at hiU
    have hi : i<10 := hUL ▸ hiU
    have hwu : label U i=w := label_idx hwU
    have hwj : looseAuditCodeIdx V w=j := idx_label hVN hjV
    have hjI : labelValue P i=j := (hI w hwU).symm.trans hwj
    have hx : (looseAuditLabelSetMask U W).testBit i=true :=
      (looseAuditLabelSetMask_bit U W i).mpr ⟨hi,hwu.symm ▸ hw⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hx⟩,hjI⟩
  · intro hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    obtain ⟨hi10,hx⟩ := (looseAuditLabelSetMask_bit U W i).mp (List.mem_filter.mp hi).2
    let w := label U i
    have hiU : i<U.length := hUL ▸ hi10
    have hwU : w∈U := label_mem hiU
    have hwV := hUV hwU
    have hwi : looseAuditCodeIdx U w=i := idx_label hUN hiU
    have hwm : looseAuditCodeIdx V w=labelValue P i := by
      have h := hI w hwU
      change looseAuditCodeIdx V w=labelValue P (looseAuditCodeIdx U w) at h
      simpa only [hwi] using h
    have hh : V.idxOf w<V.length := List.idxOf_lt_length_iff.mpr hwV
    rw [looseAudit_indices_agree V w,hwm,hVL] at hh
    have hLabel : label V (labelValue P i)=w := hwm ▸ label_idx hwV
    exact ⟨hh,hLabel.symm ▸ hx⟩

theorem loose5543_relabel
    {K : Hypergraph} (hK : K.Valid) (hKm : K.edges.length=10)
    {U : List (List Nat)} (hU : U.Perm K.edges)
    (hMask : ((triples7 K).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose)
    {P : List Nat} (hP : permOK P=true)
    (hMove : ((OML.Loose5443.loose.map (commonMoveTripleMask P)).Perm OML.Loose5443.loose)) :
    (reordered U P).Perm K.edges ∧
      ((triples7 K).map (fun w=>physicalTripleMask w (reordered U P))).Perm OML.Loose5443.loose := by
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
  change ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm OML.Loose5443.loose
  rw [hLift]
  exact (hMask.map (commonMoveTripleMask P)).trans hMove



def extend (p : List Nat) : List Nat := p ++ [6,7,8,9]

private theorem extensions_ok : relabelings.all (fun p =>
    permOK (extend p) &&
      decide ((loose.map (commonMoveTripleMask (extend p))).Perm loose) &&
      (List.range 64).all (fun m => commonMoveTripleMask (extend p) m == move p m)) = true := by decide +kernel

private theorem chosen {s u v : Nat} (hs : s∈countCodes 4) (hu : u∈countCodes 2)
    (hv : v∈countCodes 2) (ha : admitted10 s u v = true) :
    ∃ p∈relabelings, images s u v p ∈ reps := by
  have hh : admissible s u v=true := by
    apply List.all_eq_true.mpr
    intro i hi
    exact List.all_eq_true.mp ha _ (List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hi) (by decide : 6<10)))
  rw [←count4] at hs
  rw [←count2] at hu hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rows s hs) u hu) v hv
  simp only [hh,Bool.not_true,Bool.false_or] at h
  obtain ⟨p,hp,hrep⟩ := List.any_eq_true.mp h
  exact ⟨p,hp,List.contains_iff_mem.mp hrep⟩

theorem actual_canonical_links
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {f g j : List Nat} (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([j,f,g] : List (List Nat)).Nodup)
    (h4f : twoHits (clear H Q) f=4) (h4g : twoHits (clear H Q) g=4)
    (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose) :
    ∃ (P : List Nat) (f' g' : List Nat),
      permOK P=true ∧ ((f'=f ∧ g'=g) ∨ (f'=g ∧ g'=f)) ∧
      (reordered U P).Perm (clear H Q).edges ∧
      ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w (reordered U P))).Perm loose ∧
      looseAuditHoleCodes (clear H Q) (reordered U P) j f' g' ∈ reps ∧
      (∀ (M : Matching (List Nat)) (E : List Nat), M.support⊆U → represents U M E →
        represents (reordered U P) M (E.map (remask P))) := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  change K.edges.length=10 at hmK
  have hn := hU.nodup_iff.mpr hK.2.1
  have hl := hU.length_eq.trans hmK
  obtain ⟨s,u,v,hC,hs,hu,hv,had⟩ := actual_loose_5443_hole_constraints
    hH ht hm hQ hQ4 ha hf hg hj hN h4f h4g h3j hFree hU hMaskU
  obtain ⟨p,hp,hi⟩ := chosen hs hu hv had
  have hh := List.all_eq_true.mp extensions_ok p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hP,htp⟩,hco⟩ := hh
  obtain ⟨hV,htrip⟩ := loose5543_relabel hK hmK hU hMaskU hP htp
  have bits {k m : Nat} (hm : m∈countCodes k) : commonMoveTripleMask (extend p) m = move p m :=
    beq_iff_eq.mp (List.all_eq_true.mp hco m (List.mem_filter.mp hm).1)
  have hc' : looseAuditLabelSetMask U (physicalHoleList K j)=s ∧
      looseAuditLabelSetMask U (physicalHoleList K f)=u ∧ looseAuditLabelSetMask U (physicalHoleList K g)=v := by
    simpa only [looseAuditHoleCodes,List.cons.injEq,and_true] using hC
  have hj' := (looseAuditLabelSetMask_move (physicalHoleList K j) hn hl hP).trans
    ((congrArg (commonMoveTripleMask (extend p)) hc'.1).trans (bits hs))
  have hf' := (looseAuditLabelSetMask_move (physicalHoleList K f) hn hl hP).trans
    ((congrArg (commonMoveTripleMask (extend p)) hc'.2.1).trans (bits hu))
  have hg' := (looseAuditLabelSetMask_move (physicalHoleList K g) hn hl hP).trans
    ((congrArg (commonMoveTripleMask (extend p)) hc'.2.2).trans (bits hv))
  have transLinks (M : Matching (List Nat)) (E : List Nat) (hS : M.support⊆U) (hr : represents U M E) :=
    reorder_rep hn hl hP hS hr
  by_cases hle : move p u ≤ move p v
  · refine ⟨extend p,f,g,hP,Or.inl ⟨rfl,rfl⟩,hV,htrip,?_,transLinks⟩
    change looseAuditHoleCodes K (reordered U (extend p)) j _ _ ∈ reps
    simp only [looseAuditHoleCodes,hj',hf',hg']
    simpa only [images,Nat.min_eq_left hle,Nat.max_eq_right hle] using hi
  · have hle' := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    refine ⟨extend p,g,f,hP,Or.inr ⟨rfl,rfl⟩,hV,htrip,?_,transLinks⟩
    change looseAuditHoleCodes K (reordered U (extend p)) j _ _ ∈ reps
    simp only [looseAuditHoleCodes,hj',hf',hg']
    simpa only [images,Nat.min_eq_right hle',Nat.max_eq_left hle'] using hi

#print axioms actual_canonical_links
end ShanRankNineArithmetic.B51Geometry.LooseTransport20

namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
macro "looseTr20Priv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "TM" => looseTr20Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "TS" => looseTr20Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset

/-- Numeric domain for a matching of pairs on exactly the labels outside the hole mask. -/
def domain (m : Nat) := (List.range 10).filter (fun i=> !m.testBit i)

theorem physical_matching_on_domain {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {l : List Nat} (hl : l∈outsideLines H K)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hVL : V.length=10)
    {m k : Nat} (hmask : looseAuditLabelSetMask V (physicalHoleList K l)=m)
    (hd : (domain m).length=2*k) :
    ∃ E∈matchings k (domain m), represents V (TM hH hK hSub l hl) E := by
  have hs := fun {x : List Nat} (hx : x∈(TM hH hK hSub l hl).support) =>
    hV.symm.subset (TS hH hK hSub hl hx)
  apply physical_enumeration_on (hV.nodup_iff.mpr hK.2.1) (@hs) (List.nodup_range.sublist List.filter_sublist) hd
  · intro i hi
    exact hVL ▸ List.mem_range.mp (List.mem_filter.mp hi).1
  · intro x hx
    have hi : looseAuditCodeIdx V x<V.length := (looseAudit_indices_agree V x) ▸ List.idxOf_lt_length_iff.mpr hx
    have hi10 : looseAuditCodeIdx V x<10 := hVL ▸ hi
    have hlabel : label V (looseAuditCodeIdx V x)=x := label_idx hx
    change x∈(TM hH hK hSub l hl).support ↔ looseAuditCodeIdx V x∈domain m
    rw [outer_support_iff_not_physical_hole hH hK hSub hl (hV.subset hx)]
    have hh := looseAuditLabelSetMask_bit V (physicalHoleList K l) (looseAuditCodeIdx V x)
    rw [hmask,hlabel] at hh
    simpa [domain,hi10,←hh] using (show (¬ x∈physicalHoleList K l) ↔
        looseAuditCodeIdx V x∈domain m from by
      simp only [domain,List.mem_filter,List.mem_range,hi10,true_and,Bool.not_eq_true']
      cases h : m.testBit (looseAuditCodeIdx V x) <;> simp_all)

theorem representative_domains : reps.all (fun row => match row with
  | [s,u,v] => (domain s).length == 6 && (domain u).length == 8 && (domain v).length == 8
  | _ => false)=true := by decide +kernel

#print axioms physical_matching_on_domain
#print axioms representative_domains
end ShanRankNineArithmetic.B51Geometry.LooseTransport20

namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
local notation "TM" => looseTr20Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "TS" => looseTr20Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "TL" => looseTr20Priv% ShanRankNineArithmetic.B50Common.outer_matching_length

/-- All four represented pair families occur simultaneously in the precise numeric
domains; no disjointness/rainbow conclusions or descriptor exclusion are asserted here. -/
theorem realizations_at_rep {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {e j f g : List Nat} (he : e∈outsideLines H K)
    (hj : j∈outsideLines H K) (hf : f∈outsideLines H K) (hg : g∈outsideLines H K)
    (h5 : twoHits K e=5) {V : List (List Nat)} (hV : V.Perm K.edges) (hVL : V.length=10)
    (hrep : looseAuditHoleCodes K V j f g ∈ reps) :
    ∃ s u v, [s,u,v] ∈ reps ∧
      ∃ A∈matchings 5 (List.range 10), ∃ S∈matchings 3 (domain s),
      ∃ N∈matchings 4 (domain u), ∃ M∈matchings 4 (domain v),
        represents V (TM hH hK hSub e he) A ∧ represents V (TM hH hK hSub j hj) S ∧
        represents V (TM hH hK hSub f hf) N ∧ represents V (TM hH hK hSub g hg) M := by
  let s := looseAuditLabelSetMask V (physicalHoleList K j)
  let u := looseAuditLabelSetMask V (physicalHoleList K f)
  let v := looseAuditLabelSetMask V (physicalHoleList K g)
  change [s,u,v] ∈ reps at hrep
  have hsize := List.all_eq_true.mp representative_domains [s,u,v] hrep
  change ((domain s).length == 6 && (domain u).length == 8 && (domain v).length == 8) = true at hsize
  simp only [Bool.and_eq_true,beq_iff_eq] at hsize
  obtain ⟨A,ha,ra⟩ := physical_enumeration (hV.nodup_iff.mpr hK.2.1) hVL
    (fun x hx=>hV.symm.subset (TS hH hK hSub he hx)) ((TL hH hK hSub he).trans h5)
  obtain ⟨S,hs,rs⟩ := physical_matching_on_domain hH hK hSub hj hV hVL (k:=3) (m:=s) rfl hsize.1.1
  obtain ⟨N,hn,rn⟩ := physical_matching_on_domain hH hK hSub hf hV hVL (k:=4) (m:=u) rfl hsize.1.2
  obtain ⟨M,hm,rm⟩ := physical_matching_on_domain hH hK hSub hg hV hVL (k:=4) (m:=v) rfl hsize.2
  exact ⟨s,u,v,hrep,A,ha,S,hs,N,hn,M,hm,ra,rs,rn,rm⟩

#print axioms realizations_at_rep
end ShanRankNineArithmetic.B51Geometry.LooseTransport20

namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Loose5443
local notation "TM" => looseTr20Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "TA" => looseTr20Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
theorem actual_four_matchings_at_rep
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (h5e : twoHits (clear H Q) e=5) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([j,f,g] : List (List Nat)).Nodup)
    (h4f : twoHits (clear H Q) f=4) (h4g : twoHits (clear H Q) g=4)
    (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose) :
    ∃ (V : List (List Nat)) (f' g' : List Nat), V.Perm (clear H Q).edges ∧
      ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w V)).Perm loose ∧
      ((f'=f ∧ g'=g) ∨ (f'=g ∧ g'=f)) ∧
      ∃ (hf' : f'∈H.star a) (hg' : g'∈H.star a) (s u v : Nat), [s,u,v] ∈ reps ∧
      ∃ A∈matchings 5 (List.range 10), ∃ S∈matchings 3 (domain s),
      ∃ N∈matchings 4 (domain u), ∃ M∈matchings 4 (domain v),
        represents V (TM hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e (TA ha he)) A ∧
        represents V (TM hH (clear_valid hH Q) (clear_edges_sublist H Q).subset j (TA ha hj)) S ∧
        represents V (TM hH (clear_valid hH Q) (clear_edges_sublist H Q).subset f' (TA ha hf')) N ∧
        represents V (TM hH (clear_valid hH Q) (clear_edges_sublist H Q).subset g' (TA ha hg')) M := by
  obtain ⟨P,F,G,hP,hFG,hV,hmV,hrow,_⟩ := actual_canonical_links
    hH ht hm hQ hQ4 ha hf hg hj hN h4f h4g h3j hFree hU hMaskU
  have hF : F∈H.star a := by rcases hFG with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hG : G∈H.star a := by rcases hFG with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  obtain ⟨_,h10,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  refine ⟨reordered U P,F,G,hV,hmV,hFG,hF,hG,?_⟩
  exact realizations_at_rep hH (clear_valid hH Q) (clear_edges_sublist H Q).subset
    (TA ha he) (TA ha hj) (TA ha hF) (TA ha hG) h5e hV (hV.length_eq.trans h10) hrow

#print axioms actual_four_matchings_at_rep
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
