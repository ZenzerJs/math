import ShanDenseUsedLeaveOrderedComplement

namespace ShanDenseSemantics.ExactMoment.LabelComplement
open TriangleDecomposition

private def decodeLabel (i : Nat) : Label :=
  ⟨i % 14, Nat.mod_lt _ (by decide)⟩

private theorem decodeLabel_val (p : Label) : decodeLabel p.val = p :=
  Fin.ext (Nat.mod_eq_of_lt p.isLt)

private theorem val_ne_iff (a b : Label) : a.val ≠ b.val ↔ a ≠ b :=
  ⟨fun h he => h (congrArg Fin.val he),fun h he => h (Fin.ext he)⟩

private def labelIndices : List Mask := labels.map Fin.val

private def pureLeaveTriangleB (F : List Mask) (a b c : Label) : Bool :=
  !pairUsedB F a b && !pairUsedB F a c && !pairUsedB F b c

private def leaveNatWeight (F : List Mask) (a b c : Mask) : Nat :=
  if pureLeaveTriangleB F (decodeLabel a) (decodeLabel b) (decodeLabel c) then 1 else 0

private theorem natWeight_swap12 (F : List Mask) (a b c : Mask) :
    leaveNatWeight F b a c = leaveNatWeight F a b c := by
  simp only [leaveNatWeight,pureLeaveTriangleB,pairUsedB_symm F (decodeLabel b) (decodeLabel a)]
  simp only [Bool.and_assoc,
    Bool.and_comm (!pairUsedB F (decodeLabel b) (decodeLabel c))
      (!pairUsedB F (decodeLabel a) (decodeLabel c))]

private theorem natWeight_swap23 (F : List Mask) (a b c : Mask) :
    leaveNatWeight F a c b = leaveNatWeight F a b c := by
  simp only [leaveNatWeight,pureLeaveTriangleB,pairUsedB_symm F (decodeLabel c) (decodeLabel b)]
  simp only [Bool.and_comm (!pairUsedB F (decodeLabel a) (decodeLabel c))
      (!pairUsedB F (decodeLabel a) (decodeLabel b))] <;> rfl

private theorem length_filter_eq_indicator {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun x => if p x then (1 : Nat) else 0)).sum := by
  simp [sum_weighted_bools,List.countP_eq_length_filter]

private theorem label_ord_matches (F : List Mask) :
    IncidenceMoment.tripleSum labelIndices (IncidenceMoment.orderedWeight (leaveNatWeight F)) =
      (orderedLeaveTriangles F).length := by
  unfold IncidenceMoment.tripleSum labelIndices orderedLeaveTriangles allOrderedLabelTriples
    orderedDistinctTriples TriangleDecomposition.cartTriple
  simp only [List.map_map,Function.comp_def,IncidenceMoment.orderedWeight,leaveNatWeight,
    decodeLabel_val,val_ne_iff,List.filter_filter,List.filter_flatMap,List.filter_map,
    List.length_flatMap,List.length_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [length_filter_eq_indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨hab,hac,hbc⟩ := h
    simp [hab,hac,hbc,distinctTripleB,pureLeaveTriangleB,allLeaveB,leaveAdjB,
      Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  · simp [h,distinctTripleB]

private theorem sum_flatMap {α : Type} (L : List α) (g : α → List Nat) :
    (L.flatMap g).sum = (L.map (fun x => (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem label_increasing_matches (F : List Mask) :
    ((increasingEdgeTriples labelIndices).map
      (fun q => leaveNatWeight F q.1 q.2.1 q.2.2)).sum = leaveTriangles F := by
  unfold increasingEdgeTriples labelIndices leaveTriangles
  simp only [List.flatMap_map,List.map_flatMap,sum_flatMap,List.map_map,Function.comp_def,
    List.filter_map,sum_filter_if_nat_moment,leaveNatWeight,decodeLabel_val,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [length_filter_eq_indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  by_cases h : a.val < b.val ∧ b.val < c.val
  · simp [h,pureLeaveTriangleB]
  · by_cases hab : a.val < b.val
    · have hn : ¬ b.val < c.val := fun hh => h ⟨hab,hh⟩
      simp [hab,hn]
    · simp [hab]

/-- Checks the transfer between the ordered label-triple orientation and the
    already defined increasing leaveTriangles count. -/
theorem orderedLeaveTriangles_eq_six_leaveTriangles (F : List Mask) :
    (orderedLeaveTriangles F).length = 6 * leaveTriangles F := by
  have h := IncidenceMoment.ordered_sum_eq_six_increasing labelIndices (leaveNatWeight F)
      (natWeight_swap12 F) (natWeight_swap23 F)
  rw [label_ord_matches,label_increasing_matches] at h
  exact h

theorem orderedUsedTriangles_eq_leaveCounts (F : List Mask) :
    ((orderedUsedTriangles F).length : Int) =
      2184 - 36 * (orderedLeaveEdgeCount F : Int) + 3 * (orderedLeaveWedgeCount F : Int) -
        6 * (leaveTriangles F : Int) := by
  rw [orderedUsedTriangles_eq_leaveOrdered,orderedLeaveTriangles_eq_six_leaveTriangles]
  omega

#print axioms orderedLeaveTriangles_eq_six_leaveTriangles
#print axioms orderedUsedTriangles_eq_leaveCounts
end ShanDenseSemantics.ExactMoment.LabelComplement

