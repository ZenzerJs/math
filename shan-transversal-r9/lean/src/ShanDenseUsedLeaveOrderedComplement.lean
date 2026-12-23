import ShanDenseIntersectionTriangleDecomposition

namespace ShanDenseSemantics.ExactMoment.LabelComplement
open TriangleDecomposition

def labels : List Label := List.finRange 14
def allOrderedLabelTriples : List LabelTriple := orderedDistinctTriples labels

def allLeaveB (F : List Mask) (q : LabelTriple) : Bool :=
  leaveAdjB F q.1 q.2.1 && leaveAdjB F q.1 q.2.2 && leaveAdjB F q.2.1 q.2.2

def noLeaveB (F : List Mask) (q : LabelTriple) : Bool :=
  !leaveAdjB F q.1 q.2.1 && !leaveAdjB F q.1 q.2.2 && !leaveAdjB F q.2.1 q.2.2

def orderedLeaveTriangles (F : List Mask) : List LabelTriple :=
  allOrderedLabelTriples.filter (allLeaveB F)

def orderedLeaveEdgeCount (F : List Mask) : Nat := (labels.map (leaveDegree F)).sum

def orderedLeaveWedgeCount (F : List Mask) : Nat :=
  (labels.map (fun p => leaveDegree F p * (leaveDegree F p - 1))).sum

private def bitWeight (b : Bool) : Nat := if b then 1 else 0

private def edgesOn (F : List Mask) (q : LabelTriple) : Nat :=
  bitWeight (leaveAdjB F q.1 q.2.1) + bitWeight (leaveAdjB F q.1 q.2.2) +
    bitWeight (leaveAdjB F q.2.1 q.2.2)

private def wedgesOn (F : List Mask) (q : LabelTriple) : Nat :=
  let ab := leaveAdjB F q.1 q.2.1
  let ac := leaveAdjB F q.1 q.2.2
  let bc := leaveAdjB F q.2.1 q.2.2
  bitWeight (ab && ac) + bitWeight (ab && bc) + bitWeight (ac && bc)

theorem ordered_used_eq_noLeave_filter (F : List Mask) :
    orderedUsedTriangles F = allOrderedLabelTriples.filter (noLeaveB F) := by
  unfold orderedUsedTriangles allOrderedLabelTriples orderedDistinctTriples labels
  rw [List.filter_filter]
  apply List.filter_congr
  rintro ⟨x,y,z⟩ _
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · obtain ⟨hxy,hxz,hyz⟩ := h
    simp [usedLabelTriangleB,labelDistinctB,distinctTripleB,noLeaveB,leaveAdjB,
      hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz,Bool.and_assoc]
  · have hh : labelDistinctB (x,y,z) = false := by
      apply Bool.eq_false_iff.mpr
      simpa [labelDistinctB,Bool.and_eq_true,and_assoc] using h
    simp [usedLabelTriangleB,distinctTripleB,h,hh]

private theorem include_exclude (a b c : Bool) :
    bitWeight (!a && !b && !c) + (bitWeight a + bitWeight b + bitWeight c) +
        bitWeight (a && b && c) =
      1 + (bitWeight (a && b)+bitWeight (a && c)+bitWeight (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ordered_label_complement_incidence (F : List Mask) :
    (orderedUsedTriangles F).length + (allOrderedLabelTriples.map (edgesOn F)).sum +
        (orderedLeaveTriangles F).length =
      allOrderedLabelTriples.length + (allOrderedLabelTriples.map (wedgesOn F)).sum := by
  let L := allOrderedLabelTriples
  have h : (L.map (fun q => bitWeight (noLeaveB F q) + edgesOn F q +
        bitWeight (allLeaveB F q))).sum = (L.map (fun q => 1 + wedgesOn F q)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    exact include_exclude (leaveAdjB F q.1 q.2.1) (leaveAdjB F q.1 q.2.2) (leaveAdjB F q.2.1 q.2.2)
  have h1 : (L.map (fun _ => (1 : Nat))).sum = L.length := by
    simpa only [Nat.one_mul] using (sum_map_constant_nat (V:=L) (k:=1) (fun _ _ => rfl))
  rw [ordered_used_eq_noLeave_filter,orderedLeaveTriangles]
  change (L.filter (noLeaveB F)).length + (L.map (edgesOn F)).sum +
      (L.filter (allLeaveB F)).length = L.length + (L.map (wedgesOn F)).sum
  simpa only [sum_map_add_nat_moment,bitWeight,sum_weighted_bools,Nat.one_mul,
    List.countP_eq_length_filter,h1] using h

private def Lsum (f : Label → Label → Label → Nat) : Nat :=
  (labels.map fun a => (labels.map fun b => (labels.map fun c => f a b c).sum).sum).sum

private def ordWeight (f : Label → Label → Label → Nat) (a b c : Label) : Nat :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0

private theorem Lsum_congr {f g : Label → Label → Label → Nat}
    (h : ∀ a b c, f a b c = g a b c) : Lsum f = Lsum g := by
  unfold Lsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  exact h a b c

private theorem Lsum_add (f g : Label → Label → Label → Nat) :
    Lsum (fun a b c => f a b c+g a b c) = Lsum f + Lsum g := by
  simp only [Lsum,sum_map_add_nat_moment]

private theorem Lsum_swap12 (f : Label → Label → Label → Nat) :
    Lsum (fun a b c => f b a c) = Lsum f := by
  unfold Lsum
  exact sum_map_transpose_nat_moment labels labels (fun a b => (labels.map fun c => f b a c).sum)

private theorem Lsum_swap23 (f : Label → Label → Label → Nat) :
    Lsum (fun a b c => f a c b) = Lsum f := by
  unfold Lsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact sum_map_transpose_nat_moment labels labels (fun b c => f a c b)

private theorem sum_flatMap {α : Type} (L : List α) (g : α → List Nat) :
    (L.flatMap g).sum = (L.map (fun x => (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem sum_ordered_distinct (f : Label → Label → Label → Nat) :
    (allOrderedLabelTriples.map (fun q => f q.1 q.2.1 q.2.2)).sum = Lsum (ordWeight f) := by
  unfold allOrderedLabelTriples orderedDistinctTriples cartTriple Lsum
  simp only [List.filter_flatMap,List.filter_map,List.map_flatMap,sum_flatMap,List.map_map,
    Function.comp_def,sum_filter_if_nat_moment,distinctTripleB,decide_eq_true_eq,ordWeight]

private def impactAB (F : List Mask) (a b _ : Label) : Nat := bitWeight (leaveAdjB F a b)
private def impactAC (F : List Mask) (a _ c : Label) : Nat := bitWeight (leaveAdjB F a c)
private def impactBC (F : List Mask) (_ b c : Label) : Nat := bitWeight (leaveAdjB F b c)
private def centerA (F : List Mask) (a b c : Label) : Nat :=
  bitWeight (leaveAdjB F a b && leaveAdjB F a c)
private def centerB (F : List Mask) (a b c : Label) : Nat :=
  bitWeight (leaveAdjB F a b && leaveAdjB F b c)
private def centerC (F : List Mask) (a b c : Label) : Nat :=
  bitWeight (leaveAdjB F a c && leaveAdjB F b c)

private theorem edge_mass_orientation (F : List Mask) :
    (allOrderedLabelTriples.map (edgesOn F)).sum = 3*Lsum (ordWeight (impactAB F)) := by
  have h : (allOrderedLabelTriples.map (edgesOn F)).sum =
      Lsum (fun a b c => ordWeight (impactAB F) a b c +
        ordWeight (impactAC F) a b c + ordWeight (impactBC F) a b c) := by
    rw [show edgesOn F = (fun q : LabelTriple => edgesOn F (q.1,q.2.1,q.2.2)) by rfl]
    rw [sum_ordered_distinct (fun a b c => edgesOn F (a,b,c))]
    apply Lsum_congr
    intro a b c
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [ordWeight,ite_eq_left hd] <;> rfl
    · simp [ordWeight,hd]
  have hAC : Lsum (ordWeight (impactAC F)) = Lsum (ordWeight (impactAB F)) := by
    calc
      _ = Lsum (fun a b c => ordWeight (impactAB F) a c b) := by
        apply Lsum_congr
        intro a b c
        simp [ordWeight,impactAB,impactAC,ne_comm,and_left_comm]
      _ = _ := Lsum_swap23 (ordWeight (impactAB F))
  have hBC : Lsum (ordWeight (impactBC F)) = Lsum (ordWeight (impactAC F)) := by
    calc
      _ = Lsum (fun a b c => ordWeight (impactAC F) b a c) := by
        apply Lsum_congr
        intro a b c
        simp [ordWeight,impactAC,impactBC,ne_comm,and_comm]
      _ = _ := Lsum_swap12 (ordWeight (impactAC F))
  rw [h,Lsum_add,Lsum_add,hBC,hAC]
  omega

private theorem wedge_mass_orientation (F : List Mask) :
    (allOrderedLabelTriples.map (wedgesOn F)).sum = 3*Lsum (ordWeight (centerA F)) := by
  have h : (allOrderedLabelTriples.map (wedgesOn F)).sum =
      Lsum (fun a b c => ordWeight (centerA F) a b c +
        ordWeight (centerB F) a b c + ordWeight (centerC F) a b c) := by
    rw [show wedgesOn F = (fun q : LabelTriple => wedgesOn F (q.1,q.2.1,q.2.2)) by rfl]
    rw [sum_ordered_distinct (fun a b c => wedgesOn F (a,b,c))]
    apply Lsum_congr
    intro a b c
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [ordWeight,ite_eq_left hd] <;> rfl
    · simp [ordWeight,hd]
  have hB : Lsum (ordWeight (centerB F)) = Lsum (ordWeight (centerA F)) := by
    calc
      _ = Lsum (fun a b c => ordWeight (centerA F) b a c) := by
        apply Lsum_congr
        intro a b c
        simp [ordWeight,centerA,centerB,leaveAdjB_comm F b a,ne_comm,and_comm]
      _ = _ := Lsum_swap12 (ordWeight (centerA F))
  have hC : Lsum (ordWeight (centerC F)) = Lsum (ordWeight (centerB F)) := by
    calc
      _ = Lsum (fun a b c => ordWeight (centerB F) a c b) := by
        apply Lsum_congr
        intro a b c
        simp [ordWeight,centerB,centerC,leaveAdjB_comm F c b,ne_comm,and_left_comm]
      _ = _ := Lsum_swap23 (ordWeight (centerB F))
  rw [h,Lsum_add,Lsum_add,hC,hB]
  omega

private theorem count_leaveDegree (F : List Mask) (a : Label) :
    labels.countP (leaveAdjB F a) = leaveDegree F a := by
  rw [List.countP_eq_length_filter]
  unfold leaveDegree leaveNeighbors otherLabels labels
  rw [(List.nodup_finRange 14).erase_eq_filter a,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  by_cases he : b=a <;> simp [leaveAdjB,he,Bool.and_comm]

private theorem without_two_labels (a b : Label) (hne : a ≠ b) :
    (labels.filter (fun c => decide (c≠a ∧ c≠b))).length = 12 := by
  have hn : labels.Nodup := List.nodup_finRange 14
  have ha : a ∈ labels := List.mem_finRange a
  have hb : b ∈ labels := List.mem_finRange b
  have hn' : (labels.erase a).Nodup := by
    rw [hn.erase_eq_filter]; exact hn.filter _
  have hb' : b ∈ labels.erase a := hn.mem_erase_iff.mpr ⟨Ne.symm hne,hb⟩
  have he : (labels.erase a).erase b = labels.filter (fun c => decide (c≠a ∧ c≠b)) := by
    rw [hn'.erase_eq_filter,hn.erase_eq_filter,List.filter_filter]
    apply List.filter_congr
    intro c hc
    by_cases hca : c=a <;> by_cases hcb : c=b <;> simp [hca,hcb]
  rw [← he,List.length_erase_of_mem hb',List.length_erase_of_mem ha]
  decide

private theorem leave_neighbor_minus_one (F : List Mask) (a b : Label)
    (h : leaveAdjB F a b = true) :
    (labels.filter (fun c => leaveAdjB F a c && decide (c ≠ b))).length = leaveDegree F a - 1 := by
  let N := labels.filter (leaveAdjB F a)
  have hNN : N.Nodup := (List.nodup_finRange 14).filter _
  have hbN : b ∈ N := List.mem_filter.mpr ⟨List.mem_finRange b,h⟩
  have he : N.erase b = labels.filter (fun c => leaveAdjB F a c && decide (c ≠ b)) := by
    rw [hNN.erase_eq_filter]
    change ((labels.filter (leaveAdjB F a)).filter (fun c => c != b)) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro c hc
    by_cases he : c=b <;> simp [he,Bool.and_comm]
  rw [← he,List.length_erase_of_mem hbN]
  change (labels.filter (leaveAdjB F a)).length - 1 = _
  rw [← List.countP_eq_length_filter,count_leaveDegree]

private theorem sum_zero_nat {α : Type} (L : List α) :
    (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem edge_thirds (F : List Mask) (a b : Label) :
    (labels.map (fun c => ordWeight (impactAB F) a b c)).sum =
      if leaveAdjB F a b then 12 else 0 := by
  by_cases h : leaveAdjB F a b = true
  · have hne : a ≠ b := Ne.symm (mem_leaveNeighbors.mp (leaveAdjB_true.mp h)).1
    have hm : labels.map (fun c => ordWeight (impactAB F) a b c) =
        labels.map (fun c => if decide (c ≠ a ∧ c ≠ b) then (1 : Nat) else 0) := by
      apply List.map_congr_left
      intro c hc
      simp [ordWeight,impactAB,bitWeight,h,hne,ne_comm]
    rw [hm,sum_weighted_bools,Nat.one_mul,List.countP_eq_length_filter,without_two_labels a b hne]
    simp [h]
  · have hf : leaveAdjB F a b = false := Bool.eq_false_iff.mpr h
    simp [ordWeight,impactAB,bitWeight,hf,sum_zero_nat]

private theorem wedge_thirds (F : List Mask) (a b : Label) :
    (labels.map (fun c => ordWeight (centerA F) a b c)).sum =
      if leaveAdjB F a b then leaveDegree F a - 1 else 0 := by
  by_cases h : leaveAdjB F a b = true
  · have hne : a ≠ b := Ne.symm (mem_leaveNeighbors.mp (leaveAdjB_true.mp h)).1
    have hm : labels.map (fun c => ordWeight (centerA F) a b c) =
        labels.map (fun c => if leaveAdjB F a c && decide (c ≠ b) then (1 : Nat) else 0) := by
      apply List.map_congr_left
      intro c hc
      by_cases ha : leaveAdjB F a c = true
      · have hac : a ≠ c := Ne.symm (mem_leaveNeighbors.mp (leaveAdjB_true.mp ha)).1
        simp [ordWeight,centerA,bitWeight,h,ha,hne,hac,ne_comm]
      · have hf : leaveAdjB F a c = false := Bool.eq_false_iff.mpr ha
        simp [ordWeight,centerA,bitWeight,h,hf]
    rw [hm,sum_weighted_bools,Nat.one_mul,List.countP_eq_length_filter,leave_neighbor_minus_one F a b h]
    simp [h]
  · have hf : leaveAdjB F a b = false := Bool.eq_false_iff.mpr h
    simp [ordWeight,centerA,bitWeight,hf,sum_zero_nat]

private theorem ordered_edge_sum (F : List Mask) :
    Lsum (ordWeight (impactAB F)) = 12 * orderedLeaveEdgeCount F := by
  unfold Lsum orderedLeaveEdgeCount
  have hm : labels.map (fun a => (labels.map (fun b => (labels.map (fun c =>
        ordWeight (impactAB F) a b c)).sum)).sum) =
      labels.map (fun a => 12 * leaveDegree F a) := by
    apply List.map_congr_left
    intro a ha
    have hh : labels.map (fun b => (labels.map (fun c => ordWeight (impactAB F) a b c)).sum) =
        labels.map (fun b => if leaveAdjB F a b then 12 else 0) :=
      List.map_congr_left (fun b hb => edge_thirds F a b)
    rw [hh,sum_weighted_bools,count_leaveDegree]
  rw [hm,sum_map_mul_nat_moment]

private theorem ordered_wedge_sum (F : List Mask) :
    Lsum (ordWeight (centerA F)) = orderedLeaveWedgeCount F := by
  unfold Lsum orderedLeaveWedgeCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hh : labels.map (fun b => (labels.map (fun c => ordWeight (centerA F) a b c)).sum) =
      labels.map (fun b => if leaveAdjB F a b then leaveDegree F a - 1 else 0) :=
    List.map_congr_left (fun b hb => wedge_thirds F a b)
  rw [hh,sum_weighted_bools,count_leaveDegree]
  exact Nat.mul_comm _ _

theorem orderedUsedTriangles_eq_leaveOrdered (F : List Mask) :
    ((orderedUsedTriangles F).length : Int) =
      2184 - 36 * (orderedLeaveEdgeCount F : Int) + 3 * (orderedLeaveWedgeCount F : Int) -
        (orderedLeaveTriangles F).length := by
  have h := ordered_label_complement_incidence F
  have hsize : allOrderedLabelTriples.length = 2184 := by
    unfold allOrderedLabelTriples
    rw [orderedDistinctTriples_length labels (List.nodup_finRange 14)]
    decide
  rw [edge_mass_orientation,ordered_edge_sum,wedge_mass_orientation,ordered_wedge_sum,hsize] at h
  omega

#print axioms ordered_used_eq_noLeave_filter
#print axioms ordered_label_complement_incidence
#print axioms orderedUsedTriangles_eq_leaveOrdered
end ShanDenseSemantics.ExactMoment.LabelComplement

