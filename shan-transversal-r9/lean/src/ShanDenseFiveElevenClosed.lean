import ShanDenseFiveTenClosed
import M2423SemanticClosed

namespace ShanDenseSemantics.FanoMinus

/-- Exact complement after the checked semantic (24,2,3) row. -/
def remainingFourSemanticFiveRows : List (Nat × Nat × Nat) :=
  [(24,2,2),(24,2,4),(24,3,4),(25,2,4)]

theorem remainingFourSemanticFiveRows_length : remainingFourSemanticFiveRows.length = 4 := rfl

theorem remainingFourSemanticFiveRows_filter :
    remainingFourSemanticFiveRows =
      remainingFiveSemanticFiveRows.filter (fun t => decide (t ≠ (24,2,3))) := by
  decide +kernel

theorem five_rows_scope_split (t : Nat × Nat × Nat) :
    t ∈ remainingFiveSemanticFiveRows ↔
      (t = (24,2,3) ∧ t ∉ remainingFourSemanticFiveRows) ∨
      (t ≠ (24,2,3) ∧ t ∈ remainingFourSemanticFiveRows) := by
  rw [remainingFourSemanticFiveRows_filter]
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    by_cases e : t = (24,2,3)
    · exact Or.inl ⟨e,fun hh => hh.2 e⟩
    · exact Or.inr ⟨e,h,e⟩
  · rintro (⟨rfl,_⟩ | ⟨_,h,_⟩)
    · decide +kernel
    · exact h

theorem semantic_five_rows_from_eleven_and_open
    (rest : ∀ t ∈ remainingFourSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2) :
    SemanticFiveRowsChecked := by
  apply semantic_five_rows_from_ten_and_open
  intro t ht
  rcases (five_rows_scope_split t).mp ht with ⟨rfl,_⟩ | ⟨_,h⟩
  · exact M2423.five_row_24_2_3_semantic
  · exact rest t h

theorem semantic_five_rows_from_eleven_and_mixed
    (rest : ∀ t ∈ remainingFourSemanticFiveRows, FiveRowEvidence t) :
    SemanticFiveRowsChecked :=
  semantic_five_rows_from_eleven_and_open (fun t ht => semantic_of_five_row_evidence (rest t ht))

theorem residue_length_le_four_from_eleven_and_open {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingFourSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_eleven_and_open rest)
    hm htr hl hN hno hdeg ha hb hab

theorem residue_length_le_four_from_eleven_and_mixed {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingFourSemanticFiveRows, FiveRowEvidence t)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_eleven_and_mixed rest)
    hm htr hl hN hno hdeg ha hb hab

#print axioms five_rows_scope_split
#print axioms M2423.five_row_24_2_3_semantic
#print axioms semantic_five_rows_from_eleven_and_open
#print axioms semantic_five_rows_from_eleven_and_mixed
#print axioms residue_length_le_four_from_eleven_and_open
#print axioms residue_length_le_four_from_eleven_and_mixed
end ShanDenseSemantics.FanoMinus
