import ShanDenseFiveThirteenClosed
import M2524SemanticClosed
import M2424M24Semantic

namespace ShanDenseSemantics.FanoMinus

/-- Both remaining w=4 cases are independently certified through the same
    checked prefix-cover interface, with separate suffix arithmetic. -/
theorem semantic_five_final_two :
    ∀ t ∈ remainingTwoSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [remainingTwoSemanticFiveRows, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact M2424M24.semantic_24_2_4
  · exact M2524.five_row_25_2_4_semantic

/-- Full semantic exclusion for the existing 15-row normalized exact-five census.
    No pending row or numeric certificate is an argument. -/
theorem semantic_five_rows_all_checked : SemanticFiveRowsChecked :=
  semantic_five_rows_from_thirteen_and_open semantic_five_final_two

/-- Explicit view of the closed semantic theorem with its census membership input. -/
theorem exact_five_normalized_row_excluded (t : Nat × Nat × Nat) (ht : t ∈ fiveRowsToCheck) :
    ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2 :=
  semantic_five_rows_all_checked t ht

theorem exact_five_census_card : fiveRowsToCheck.length = 15 := by decide +kernel

/-- Closes residue size five for the displayed actual hypergraph hypotheses.
    This is not a claim that residues of sizes zero through four are impossible. -/
theorem residue_length_le_four {H : List Mask} {a b : Mask}
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows semantic_five_rows_all_checked
    hm htr hl hN hno hdeg ha hb hab

#print axioms semantic_five_final_two
#print axioms semantic_five_rows_all_checked
#print axioms exact_five_normalized_row_excluded
#print axioms exact_five_census_card
#print axioms residue_length_le_four
#check residue_length_le_four
end ShanDenseSemantics.FanoMinus
