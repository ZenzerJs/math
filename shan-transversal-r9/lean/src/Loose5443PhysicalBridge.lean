import Loose5443Masks
import B51ThreeActualModel
import B51ThreePhysicalHoleCap
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51Loose5443BookPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "BK_at_most_one_common" => b51Loose5443BookPriv% ShanRankNineArithmetic.at_most_one_common
local notation "BK_star_iff" => b51Loose5443BookPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "BK_outer_point_info" => b51Loose5443BookPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "BK_outerMatching" => b51Loose5443BookPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "BK_outer_matching_length" => b51Loose5443BookPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "BK_star_anchor_outer" => b51Loose5443BookPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "BK_outer_matching_separated" => b51Loose5443BookPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "BK_outer_support_subset" => b51Loose5443BookPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "BK_degree_point_count_identity" => b51Loose5443BookPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero

def looseAuditBits : List Nat → Nat
  | [] => 0
  | d::ds => 2^d ||| looseAuditBits ds

theorem looseAuditBits_mem (A : List Nat) (d : Nat) : (looseAuditBits A).testBit d=true ↔ d∈A := by
  induction A with
  | nil => simp [looseAuditBits]
  | cons a A ih =>
    rw [looseAuditBits,Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl


def looseAuditLabelSetMask (U W : List (List Nat)) : Nat :=
  looseAuditBits ((List.range 10).filter (fun i=>decide (label U i∈W)))

theorem looseAuditLabelSetMask_bit (U W : List (List Nat)) (i : Nat) :
    (looseAuditLabelSetMask U W).testBit i=true ↔ i<10 ∧ label U i∈W := by
  simp only [looseAuditLabelSetMask,looseAuditBits_mem,List.mem_filter,List.mem_range,decide_eq_true_eq]


def looseAuditHoleCodes (K : Hypergraph) (U : List (List Nat)) (j f g : List Nat) : List Nat :=
  [looseAuditLabelSetMask U (physicalHoleList K j),
    looseAuditLabelSetMask U (physicalHoleList K f),looseAuditLabelSetMask U (physicalHoleList K g)]


abbrev looseAuditCodeIdx (V : List (List Nat)) (w : List Nat) : Nat :=
  @List.idxOf (List Nat) (@instBEqOfDecidableEq (List Nat) inferInstance) w V

theorem looseAudit_indices_agree (V : List (List Nat)) (w : List Nat) :
    V.idxOf w=looseAuditCodeIdx V w := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    change List.idxOf w (v::V)=looseAuditCodeIdx (v::V) w
    simp only [looseAuditCodeIdx,List.idxOf_cons]
    by_cases h : w=v
    · simp [h]
    · have hn : v≠w := Ne.symm h
      simpa [h,hn,looseAuditCodeIdx] using congrArg Nat.succ ih

theorem looseAudit_label_load {K : Hypergraph} (hK : K.Valid)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hLen : V.length=10) (hN : V.Nodup)
    (hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm OML.Loose5443.loose)
    {i : Nat} (hi : i<10) :
    degreeCountOn K (label V i) 3 = OML.Loose5443.loose.countP (fun t=>t.testBit i) := by
  have hiV : i<V.length := hLen ▸ hi
  have hw := label_mem (U:=V) hiV
  have hI : V.idxOf (label V i)=i :=
    (looseAudit_indices_agree V (label V i)).trans (idx_label hN hiV)
  rw [BK_degree_point_count_identity hK hK (fun _ h=>h) 3 (by decide) (hV.subset hw)]
  change (triples7 K).countP (fun p=>decide (p∈label V i))=_
  rw [←hMasks.countP_eq (fun t=>t.testBit i),List.countP_map]
  apply List.countP_congr
  intro p _
  have hh := physicalTripleMask_indexed_label p V hw
  rw [hI] at hh
  simpa only [Function.comp_def,decide_eq_true_eq] using hh.symm



theorem l5443_length_filter {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length=L.countP p := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h,ih]


theorem l5443_count_six_of_no_late {U W : List (List Nat)} {k : Nat}
    (hUN : U.Nodup) (hUL : U.length=10) (hWN : W.Nodup) (hWU : W⊆U)
    (hWL : W.length=k)
    (hEarly : ∀ i<10,label U i∈W → i<6) :
    looseAuditLabelSetMask U W∈OML.Loose5443.countCodes k := by
  let m := looseAuditLabelSetMask U W
  let R := (List.range 6).filter (fun i=>decide (label U i∈W))
  have hm : m<64 := by
    by_cases hz : m=0
    · omega
    · have hb : m.testBit m.log2=true := Nat.testBit_log2 hz
      obtain ⟨hi,hw⟩ := (looseAuditLabelSetMask_bit U W m.log2).mp hb
      change m<2^6
      exact (Nat.log2_lt hz).mp (hEarly _ hi hw)
  have hN : R.Nodup := List.filter_sublist.nodup List.nodup_range
  have hMapN : (R.map (label U)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp hN).imp_of_mem
    intro i j hi hj hne he
    have hi7 := List.mem_range.mp (List.mem_filter.mp hi).1
    have hj7 := List.mem_range.mp (List.mem_filter.mp hj).1
    have hiU : i<U.length := by omega
    have hjU : j<U.length := by omega
    apply hne
    have hh := congrArg (looseAuditCodeIdx U) he
    exact (idx_label hUN hiU).symm.trans (hh.trans (idx_label hUN hjU))
  have hMap : (R.map (label U)).Perm W := by
    apply (List.perm_ext_iff_of_nodup hMapN hWN).mpr
    intro w
    constructor
    · intro hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      exact decide_eq_true_eq.mp (List.mem_filter.mp hi).2
    · intro hw
      have hwU := hWU hw
      let i := looseAuditCodeIdx U w
      have hi0 : U.idxOf w<U.length := List.idxOf_lt_length_iff.mpr hwU
      rw [looseAudit_indices_agree U w] at hi0
      have hi10 : i<10 := hUL ▸ hi0
      have hLabel : label U i=w := label_idx hwU
      have hL : label U i∈W := hLabel.symm ▸ hw
      have hi7 := hEarly i hi10 hL
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi7,decide_eq_true hL⟩,hLabel⟩
  have hLen' : R.length=W.length := by simpa only [List.length_map] using hMap.length_eq
  have hLen : R.length=k := hLen'.trans hWL
  have hbFilt : (List.range 6).filter m.testBit=R := by
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [looseAuditLabelSetMask_bit,decide_eq_true_eq]
    have hi0 := List.mem_range.mp hi
    exact ⟨fun h=>h.2,fun h=>⟨by omega,h⟩⟩
  have hCnt : (List.range 6).countP m.testBit=k := by
    rw [List.countP_eq_length_filter,hbFilt,hLen]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hm,beq_iff_eq.mpr hCnt⟩

theorem actual_loose_5443_hole_constraints
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {f g j : List Nat} (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([j,f,g] : List (List Nat)).Nodup)
    (h4f : twoHits (clear H Q) f=4) (h4g : twoHits (clear H Q) g=4)
    (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose) :
    ∃ s u v, looseAuditHoleCodes (clear H Q) U j f g=[s,u,v] ∧
      s∈OML.Loose5443.countCodes 4 ∧ u∈OML.Loose5443.countCodes 2 ∧ v∈OML.Loose5443.countCodes 2 ∧
      OML.Loose5443.admitted10 s u v=true := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hUN := hU.nodup_iff.mpr hK.2.1
  have hmSize : K.m=10 := hmK
  change K.edges.length=10 at hmK
  have hUL := hU.length_eq.trans hmK
  let s := looseAuditLabelSetMask U (physicalHoleList K j)
  let u := looseAuditLabelSetMask U (physicalHoleList K f)
  let v := looseAuditLabelSetMask U (physicalHoleList K g)
  have hAdmit : OML.Loose5443.admitted10 s u v=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi0 := List.mem_range.mp hi
    have hiU : i<U.length := hUL ▸ hi0
    let w := label U i
    have hwK : w∈K.edges := hU.subset (label_mem hiU)
    let p := fun (l : List Nat)=>decide (w∈physicalHoleList K l)
    let L := ([j,f,g] : List (List Nat)).filter p
    have hLsub : L⊆anchorHoleLines H K a w := by
      intro l hl
      obtain ⟨hMem,hMem'⟩ := List.mem_filter.mp hl
      have hu : l=j∨l=f∨l=g := by simpa using hMem
      have hStar : l∈H.star a := by rcases hu with rfl|rfl|rfl <;> assumption
      have hHole : w∈physicalHoleList K l := decide_eq_true_eq.mp hMem'
      exact List.mem_filter.mpr ⟨hStar,(List.mem_filter.mp hHole).2⟩
    have hLN : L.Nodup := hN.sublist List.filter_sublist
    have hLlen := hLN.length_le_of_subset hLsub
    have hC0 := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
    have hd := looseAudit_label_load hK hU hUL hUN hMaskU hi0
    have hSize : ([s,u,v] : List Nat).countP (fun m=>m.testBit i)=L.length := by
      change (([j,f,g] : List (List Nat)).map (fun l=>looseAuditLabelSetMask U (physicalHoleList K l))).countP
        (fun m=>m.testBit i)=L.length
      rw [List.countP_map]
      have hc :
          ([j,f,g] : List (List Nat)).countP ((fun m=>m.testBit i) ∘
            fun l=>looseAuditLabelSetMask U (physicalHoleList K l)) =
          ([j,f,g] : List (List Nat)).countP p := by
        apply List.countP_congr
        intro l _
        simp only [Function.comp_apply,looseAuditLabelSetMask_bit,p,decide_eq_true_eq]
        exact ⟨fun h=>h.2,fun h=>⟨hi0,h⟩⟩
      exact hc.trans (l5443_length_filter p [j,f,g]).symm
    apply decide_eq_true
    rw [hSize,←hd]
    exact Nat.le_trans hLlen hC0
  have ho {l : List Nat} {m : Nat} (hm0 : m=looseAuditLabelSetMask U (physicalHoleList K l))
      (hmMem : m∈([s,u,v] : List Nat)) {i : Nat} (hi : i<10)
      (hHole : label U i∈physicalHoleList K l) : i<6 := by
    apply Classical.byContradiction
    intro hLate
    have hCap := decide_eq_true_eq.mp (List.all_eq_true.mp hAdmit i (List.mem_range.mpr hi))
    have hZ := (by decide +kernel : ∀ i∈List.range 10,6≤i→OML.Loose5443.loose.countP (fun m=>m.testBit i)=0)
      i (List.mem_range.mpr hi) (Nat.le_of_not_gt hLate)
    have hBit : m.testBit i=true := hm0.symm ▸ (looseAuditLabelSetMask_bit U (physicalHoleList K l) i).mpr ⟨hi,hHole⟩
    have hPos : 0<([s,u,v] : List Nat).countP (fun m=>m.testBit i) :=
      List.countP_pos_iff.mpr ⟨m,hmMem,hBit⟩
    omega
  have cards {l : List Nat} (hl : l∈H.star a) {n k : Nat} (hn : twoHits K l=n) (hk : 10= k+2*n)
      {m : Nat} (hm0 : m=looseAuditLabelSetMask U (physicalHoleList K l))
      (hh : m∈([s,u,v] : List Nat)) : m∈OML.Loose5443.countCodes k := by
    have hLabelCount : (physicalHoleList K l).length+2*twoHits K l=K.m :=
      physicalHole_label_count (H:=H) (K:=K) hH hK hSub (BK_star_anchor_outer ha hl)
    have hnL : (physicalHoleList K l).length+2*n=10 := by
      simpa only [hmSize,hn] using hLabelCount
    have hLen : (physicalHoleList K l).length=k := Nat.add_right_cancel (hnL.trans hk)
    have hWN : (physicalHoleList K l).Nodup := List.filter_sublist.nodup hK.2.1
    have hWU : physicalHoleList K l⊆U := fun _ hw=>hU.symm.subset (physicalHole_spec.mp hw).1
    rw [hm0]
    exact l5443_count_six_of_no_late hUN hUL hWN hWU hLen (fun _ hi hw=>ho hm0 hh hi hw)
  refine ⟨s,u,v,rfl,?_,?_,?_,hAdmit⟩
  · exact cards hj h3j (by decide) rfl (by simp)
  · exact cards hf h4f (by decide) rfl (by simp)
  · exact cards hg h4g (by decide) rfl (by simp)

#print axioms l5443_count_six_of_no_late
#print axioms actual_loose_5443_hole_constraints
/-- Actual labelled hole masks now covered by the finite normalized table.
 This does not yet rule out any one normalized descriptor. -/
theorem actual_loose_5443_hole_table
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {f g j : List Nat} (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([j,f,g] : List (List Nat)).Nodup)
    (h4f : twoHits (clear H Q) f=4) (h4g : twoHits (clear H Q) g=4)
    (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm OML.Loose5443.loose) :
    ∃ s u v : Nat, looseAuditHoleCodes (clear H Q) U j f g=[s,u,v] ∧
      ∃ p : List Nat, p.Perm (List.range 6) ∧
        (OML.Loose5443.loose.map (OML.Loose5443.move p)).Perm OML.Loose5443.loose ∧
        OML.Loose5443.images s u v p ∈ OML.Loose5443.reps := by
  obtain ⟨s,u,v,hC,hs,hu,hv,hcap⟩ := actual_loose_5443_hole_constraints
    hH ht hm hQ hQ4 ha hf hg hj hN h4f h4g h3j hFree hU hMaskU
  refine ⟨s,u,v,hC,OML.Loose5443.exhaustive hs hu hv ?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  exact List.all_eq_true.mp hcap i (List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hi) (by decide : 6<10)))
#print axioms actual_loose_5443_hole_table
end ShanRankNineArithmetic.B51Geometry
