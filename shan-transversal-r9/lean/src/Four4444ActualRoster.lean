import Four4444CommonRoster
import Four4444LooseRoster
import Four4444ExactHoleDeficit
import B51ThreeActualModel
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero OML.Four4444
def modelAuditBits : List Nat → Nat
  | [] => 0
  | d::ds => 2^d ||| modelAuditBits ds

theorem modelAuditBits_mem (A : List Nat) (d : Nat) : (modelAuditBits A).testBit d=true ↔ d∈A := by
  induction A with
  | nil => simp [modelAuditBits]
  | cons a A ih =>
    rw [modelAuditBits,Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl


def modelAuditLabelSetMask (U W : List (List Nat)) : Nat :=
  modelAuditBits ((List.range 10).filter (fun i=>decide (label U i∈W)))

theorem modelAuditLabelSetMask_bit (U W : List (List Nat)) (i : Nat) :
    (modelAuditLabelSetMask U W).testBit i=true ↔ i<10 ∧ label U i∈W := by
  simp only [modelAuditLabelSetMask,modelAuditBits_mem,List.mem_filter,List.mem_range,decide_eq_true_eq]


abbrev modelAuditCodeIdx (V : List (List Nat)) (w : List Nat) : Nat :=
  @List.idxOf (List Nat) (@instBEqOfDecidableEq (List Nat) inferInstance) w V

theorem modelAudit_indices_agree (V : List (List Nat)) (w : List Nat) :
    V.idxOf w=modelAuditCodeIdx V w := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    change List.idxOf w (v::V)=modelAuditCodeIdx (v::V) w
    simp only [modelAuditCodeIdx,List.idxOf_cons]
    by_cases h : w=v
    · simp [h]
    · have hn : v≠w := Ne.symm h
      simpa [h,hn,modelAuditCodeIdx] using congrArg Nat.succ ih

theorem modelAudit_label_load {T : List Nat} {K : Hypergraph} (hK : K.Valid)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hLen : V.length=10) (hN : V.Nodup)
    (hMasks : ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm T)
    {i : Nat} (hi : i<10) :
    degreeCountOn K (label V i) 3 = T.countP (fun t=>t.testBit i) := by
  have hiV : i<V.length := hLen ▸ hi
  have hw := label_mem (U:=V) hiV
  have hI : V.idxOf (label V i)=i :=
    (modelAudit_indices_agree V (label V i)).trans (idx_label hN hiV)
  rw [(b51Priv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity) hK hK (fun _ h=>h) 3 (by decide) (hV.subset hw)]
  change (triples7 K).countP (fun p=>decide (p∈label V i))=_
  rw [←hMasks.countP_eq (fun t=>t.testBit i),List.countP_map]
  apply List.countP_congr
  intro p _
  have hh := physicalTripleMask_indexed_label p V hw
  rw [hI] at hh
  simpa only [Function.comp_def,decide_eq_true_eq] using hh.symm



theorem fourCode_length_filter {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length=L.countP p := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h,ih]


theorem count_bounded_mask {width : Nat} {U W : List (List Nat)} {k : Nat}
    (hWidth : width≤10) (hUN : U.Nodup) (hUL : U.length=10) (hWN : W.Nodup) (hWU : W⊆U)
    (hWL : W.length=k)
    (hEarly : ∀ i<10,label U i∈W → i<width) :
    modelAuditLabelSetMask U W∈countCodes width k := by
  let m := modelAuditLabelSetMask U W
  let R := (List.range width).filter (fun i=>decide (label U i∈W))
  have hm : m<2^width := by
    by_cases hz : m=0
    · exact hz ▸ Nat.two_pow_pos width
    · have hb : m.testBit m.log2=true := Nat.testBit_log2 hz
      obtain ⟨hi,hw⟩ := (modelAuditLabelSetMask_bit U W m.log2).mp hb
      change m<2^width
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
    have hh := congrArg (modelAuditCodeIdx U) he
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
      let i := modelAuditCodeIdx U w
      have hi0 : U.idxOf w<U.length := List.idxOf_lt_length_iff.mpr hwU
      rw [modelAudit_indices_agree U w] at hi0
      have hi10 : i<10 := hUL ▸ hi0
      have hLabel : label U i=w := label_idx hwU
      have hL : label U i∈W := hLabel.symm ▸ hw
      have hi7 := hEarly i hi10 hL
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi7,decide_eq_true hL⟩,hLabel⟩
  have hLen' : R.length=W.length := by simpa only [List.length_map] using hMap.length_eq
  have hLen : R.length=k := hLen'.trans hWL
  have hbFilt : (List.range width).filter m.testBit=R := by
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [modelAuditLabelSetMask_bit,decide_eq_true_eq]
    have hi0 := List.mem_range.mp hi
    exact ⟨fun h=>h.2,fun h=>⟨by omega,h⟩⟩
  have hCnt : (List.range width).countP m.testBit=k := by
    rw [List.countP_eq_length_filter,hbFilt,hLen]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hm,beq_iff_eq.mpr hCnt⟩


def physicalCodes (H K : Hypergraph) (a : Nat) (U : List (List Nat)) : List Nat :=
    (H.star a).map (fun l=>modelAuditLabelSetMask U (physicalHoleList K l))

theorem actual_roster_input {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h4 : ∀ e∈H.star a,twoHits (clear H Q) e=4)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges) {T : List Nat}
    (hT : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm T)
    {width : Nat} (hw : width≤10)
    (hLate : ∀ i∈List.range 10, width≤i → T.countP (fun m=>m.testBit i)=0) :
    let W := physicalCodes H (clear H Q) a U
    W.length=4 ∧ W⊆countCodes width 2 ∧ OML.Four4444.cap T W=true := by
  let K := clear H Q
  let W := physicalCodes H K a U
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hUN := hU.nodup_iff.mpr hK.2.1
  have hUL : U.length=10 := hU.length_eq.trans hmK
  have hCount {i : Nat} (hi : i<10) :
      W.countP (fun m=>m.testBit i) = (anchorHoleLines H K a (label U i)).length := by
    let w := label U i
    have hwK : w∈K.edges := hU.subset (label_mem (hUL ▸ hi))
    change ((H.star a).map (fun l=>modelAuditLabelSetMask U (physicalHoleList K l))).countP _=_
    rw [List.countP_map,anchorHoleLines,←List.countP_eq_length_filter]
    apply List.countP_congr
    intro z _
    simp only [Function.comp_apply,modelAuditLabelSetMask_bit,physicalHoleList,List.mem_filter]
    exact ⟨fun h=>h.2.2,fun h=>⟨hi,hwK,h⟩⟩
  have hc : OML.Four4444.cap T W=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hl := List.mem_range.mp hi
    have hg := modelAudit_label_load hK hU hUL hUN hT hl
    apply decide_eq_true
    rw [hCount hl,←hg]
    exact lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree (hU.subset (label_mem (hUL ▸ hl)))
  have cards (l : List Nat) (hl : l∈H.star a) (hcW : modelAuditLabelSetMask U (physicalHoleList K l)∈W) :
      modelAuditLabelSetMask U (physicalHoleList K l)∈countCodes width 2 := by
    have hh := (physicalHole_label_count hH hK (clear_edges_sublist H Q).subset
      ((b51Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer) ha hl)).trans hmK
    rw [h4 l hl] at hh
    apply count_bounded_mask hw hUN hUL (List.filter_sublist.nodup hK.2.1)
      (fun _ hp=>hU.symm.subset (physicalHole_spec.mp hp).1)
      (Nat.add_right_cancel (show (physicalHoleList K l).length + 8=2+8 from hh))
    intro i hi hp
    apply Classical.byContradiction
    intro hlate
    have hz := hLate i (List.mem_range.mpr hi) (Nat.le_of_not_gt hlate)
    have hcap := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
    have hbit := (modelAuditLabelSetMask_bit U (physicalHoleList K l) i).mpr ⟨hi,hp⟩
    have hpos : 0 < W.countP (fun m=>m.testBit i) := List.countP_pos_iff.mpr ⟨_,hcW,hbit⟩
    omega
  refine ⟨?_,?_,hc⟩
  · change ((H.star a).map _).length=4
    rw [List.length_map,(b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len)]
    exact (hQ.1 a ha).2
  · intro m hmW
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hmW
    exact cards l hl hmW

/-- Both t3=3 models covered from an actual 4444 anchor. Raw roster and
    orbit membership are necessary conditions, not exclusions. -/
theorem actual_4444_seven_or_nineteen
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h4 : ∀ e∈H.star a,twoHits (clear H Q) e=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ U, U.Perm K.edges ∧
      let W := sort (physicalCodes H K a U)
      (((triples7 K).map (fun x=>physicalTripleMask x U) = Common.model) ∧ W∈Common.raw ∧
        ∃ p, renames 7 Common.model p=true ∧ images p W∈Common.reps) ∨
      (((triples7 K).map (fun x=>physicalTripleMask x U) = Loose.model) ∧ W∈Loose.raw ∧
        ∃ p, renames 6 Loose.model p=true ∧ images p W∈Loose.reps) := by
  obtain ⟨U,x,y,z,hU,_,_,hxyz,hcases⟩ := actual_three_residual_triple_models hH ht hm hQ hQ4 h3
  refine ⟨U,hU,?_⟩
  rcases hcases with ⟨_,hc⟩|⟨_,hl⟩
  · have ht' : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U))=Common.model := by
      simpa only [Common.model,hxyz,List.map_cons,List.map_nil] using hc
    obtain ⟨hlength,hp,had⟩ := actual_roster_input hH ht hm hQ hQ4 ha hFree h4 hU
      (ht' ▸ List.Perm.refl _) (width:=7) (by decide)
      (by decide +kernel : ∀ i∈List.range 10,7≤i → Common.model.countP (fun m=>m.testBit i)=0)
    exact Or.inl ⟨ht',Common.normalized hlength hp had⟩
  · have ht' : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U))=Loose.model := by
      simpa only [Loose.model,hxyz,List.map_cons,List.map_nil] using hl
    obtain ⟨hlength,hp,had⟩ := actual_roster_input hH ht hm hQ hQ4 ha hFree h4 hU
      (ht' ▸ List.Perm.refl _) (width:=6) (by decide)
      (by decide +kernel : ∀ i∈List.range 10,6≤i → Loose.model.countP (fun m=>m.testBit i)=0)
    exact Or.inr ⟨ht',Loose.normalized hlength hp had⟩

#print axioms actual_4444_seven_or_nineteen
end ShanRankNineArithmetic.B51Geometry.Four4444
