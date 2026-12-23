import ShanDenseFiveSemantic
import M2426Row2426
import M2526Row2526
import M2435Row2435
import Five62Row2436
import DenseFive2446
import DenseFive2535Final
import DenseFive2536

namespace ShanDenseSemantics.FanoMinus

/-- Exact complement of the seven already verified raw rows, in their
    original normalization order. -/
def openSemanticFiveRows : List (Nat × Nat × Nat) :=
  [(24,2,2),(24,2,3),(24,2,4),(24,2,5),(24,3,4),(25,2,3),(25,2,4),(25,2,5)]

theorem semantic_five_rows_from_seven_and_open
    (rest : ∀ t ∈ openSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2) :
    SemanticFiveRowsChecked := by
  intro t ht
  simp only [fiveRowsToCheck,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rest _ (by decide)
  · exact rest _ (by decide)
  · exact rest _ (by decide)
  · exact rest _ (by decide)
  · exact semantic_of_turbo_false M2426Next.five_row_24_2_6
  · exact rest _ (by decide)
  · exact semantic_of_turbo_false M2435N.five_row_24_3_5
  · exact semantic_of_turbo_false Five62.five_row_24_3_6
  · exact semantic_of_turbo_false five_row_24_4_6
  · exact rest _ (by decide)
  · exact rest _ (by decide)
  · exact rest _ (by decide)
  · exact semantic_of_turbo_false M2526Next.five_row_25_2_6
  · exact semantic_of_turbo_false five_row_25_3_5
  · exact semantic_of_turbo_false five_row_25_3_6

theorem semantic_five_rows_from_seven_and_mixed
    (rest : ∀ t ∈ openSemanticFiveRows, FiveRowEvidence t) : SemanticFiveRowsChecked :=
  semantic_five_rows_from_seven_and_open (fun t ht => semantic_of_five_row_evidence (rest t ht))

theorem residue_length_le_four_from_seven_raw_and_mixed {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ openSemanticFiveRows, FiveRowEvidence t)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬ HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_seven_and_mixed rest)
    hm htr hl hN hno hdeg ha hb hab

#print axioms semantic_five_rows_from_seven_and_open
#print axioms semantic_five_rows_from_seven_and_mixed
#print axioms residue_length_le_four_from_seven_raw_and_mixed
end ShanDenseSemantics.FanoMinus
