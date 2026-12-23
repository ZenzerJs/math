import B51Four456PhysicalMasks
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49 B51Zero
def linkBits : List Nat → Nat
  | [] => 0
  | d::ds => 2^d ||| linkBits ds

theorem linkBits_mem (A : List Nat) (d : Nat) : (linkBits A).testBit d=true ↔ d∈A := by
  induction A with
  | nil => simp [linkBits]
  | cons a A ih =>
    rw [linkBits,Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

abbrev codeIdx (V : List (List Nat)) (w : List Nat) : Nat :=
  @List.idxOf (List Nat) (@instBEqOfDecidableEq (List Nat) inferInstance) w V

theorem physical_and_matching_indices_agree (V : List (List Nat)) (w : List Nat) :
    V.idxOf w=codeIdx V w := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    change List.idxOf w (v::V)=codeIdx (v::V) w
    simp only [codeIdx,List.idxOf_cons]
    by_cases h : w=v
    · simp [h]
    · have hn : v≠w := Ne.symm h
      simpa [h,hn,codeIdx] using congrArg Nat.succ ih

def move (P : List Nat) (t : Nat) : Nat := linkBits ((ends t).map (labelValue P))

theorem common_reordered_subset {U : List (List Nat)} {P : List Nat}
    (hu : U.length=10) (hp : permOK P=true) : reordered U P⊆U := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  apply label_mem
  rw [hu,←(perm_facts hp).1]
  exact List.idxOf_lt_length_iff.mpr ((perm_facts hp).2.2.1 j (List.mem_range.mp hj))

set_option maxHeartbeats 250000 in
theorem move_physical (x : Nat) {U : List (List Nat)} {P : List Nat}
    (hn : U.Nodup) (hu : U.length=10) (hp : permOK P=true) :
    physicalTripleMask x (reordered U P)=move P (physicalTripleMask x U) := by
  let V := reordered U P
  obtain ⟨hVN,hVL,hUV,hMap⟩ := reorder_ok hn hu hp
  have hVU : V⊆U := common_reordered_subset hu hp
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [move,linkBits_mem]
  constructor
  · intro hj
    have hj10 : j<10 := by
      apply Classical.byContradiction
      intro h
      have hvlen : V.length=10 := hVL
      have hB := physical_mask_lt x V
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

theorem permOK_from_perm {P : List Nat} (hp : P.Perm (List.range 10)) : permOK P=true := by
  simp only [permOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  refine ⟨⟨⟨hp.length_eq.trans (List.length_range),?_⟩,?_⟩,hp.nodup_iff.mpr List.nodup_range⟩
  · intro i hi
    exact List.mem_range.mp (hp.subset hi)
  · exact fun _ hi=>hp.symm.subset hi

theorem rename_physical {K : Hypergraph} (hK : K.Valid) {U : List (List Nat)} {P canon : List Nat}
    (hU : U.Perm K.edges) (hlen : K.m=10)
    (hp : P.Perm (List.range 10)) (hh : ((physicalMaskList K U).map (move P)).Perm canon) :
    ∃ V : List (List Nat), V.Perm K.edges ∧ (physicalMaskList K V).Perm canon := by
  have hp' := permOK_from_perm hp
  have hu := hU.length_eq.trans hlen
  have hn := hU.nodup_iff.mpr hK.2.1
  obtain ⟨hvN,_,huv,_⟩ := reorder_ok hn hu hp'
  let V := reordered U P
  have hvu := common_reordered_subset (U:=U) hu hp'
  have hVU : V.Perm U := (List.perm_ext_iff_of_nodup hvN hn).mpr
    (fun x=> ⟨fun g=>hvu g,fun g=>huv g⟩)
  refine ⟨V,hVU.trans hU,?_⟩
  change ((triples7 K).map (fun x=>physicalTripleMask x V)).Perm canon
  unfold physicalMaskList at hh
  rw [List.map_map] at hh
  have he : (triples7 K).map (fun x=>physicalTripleMask x V)=
      (triples7 K).map (move P ∘ fun x=>physicalTripleMask x U) :=
    List.map_congr_left (fun x _=>move_physical x hn hu hp')
  rw [he]; exact hh
end ShanRankNineArithmetic.B51Geometry.FourSix
