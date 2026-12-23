import ShanDenseFiveMixedAggregate
import M2425BothSemantic

namespace ShanDenseSemantics.FanoMinus

/-- The six exact-five rows not consumed by the seven raw and two semantic
    exclusions imported here. Order is inherited from fiveRowsToCheck. -/
def remainingSixSemanticFiveRows : List (Nat × Nat × Nat) :=
  [(24,2,2),(24,2,3),(24,2,4),(24,3,4),(25,2,3),(25,2,4)]

theorem remainingSixSemanticFiveRows_length : remainingSixSemanticFiveRows.length = 6 := rfl

theorem semantic_five_rows_from_nine_and_open
    (rest : ∀ t ∈ remainingSixSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2) :
    SemanticFiveRowsChecked := by
  apply semantic_five_rows_from_seven_and_open
  intro t ht
  simp only [openSemanticFiveRows,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact M2425Census.both_exact_five_profiles.1
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact M2425Census.both_exact_five_profiles.2

theorem semantic_five_rows_from_nine_and_mixed
    (rest : ∀ t ∈ remainingSixSemanticFiveRows, FiveRowEvidence t) :
    SemanticFiveRowsChecked :=
  semantic_five_rows_from_nine_and_open (fun t ht => semantic_of_five_row_evidence (rest t ht))

/-- Conditional on the six remaining semantic exclusions only. No equality
    with the raw search Boolean is inferred for either orbit-verified row. -/
theorem residue_length_le_four_from_nine_and_open {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingSixSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬ HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_nine_and_open rest)
    hm htr hl hN hno hdeg ha hb hab

theorem residue_length_le_four_from_nine_and_mixed {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingSixSemanticFiveRows, FiveRowEvidence t)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬ HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_nine_and_mixed rest)
    hm htr hl hN hno hdeg ha hb hab

#print axioms M2425Census.both_exact_five_profiles
#print axioms semantic_five_rows_from_nine_and_open
#print axioms semantic_five_rows_from_nine_and_mixed
#print axioms residue_length_le_four_from_nine_and_open
#print axioms residue_length_le_four_from_nine_and_mixed
end ShanDenseSemantics.FanoMinus
