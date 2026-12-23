import M2423Cut17Negative
import M2423Conditional

namespace ShanDenseSemantics.FanoMinus.M2423
open M2523 M2423Literal

def uncheckedAfter17 : List (List Mask) := [lit2,lit3,lit4,lit6,lit10,lit15]

theorem uncheckedAfter17_length : uncheckedAfter17.length = 6 := rfl

/-- The current proof would be complete if the six listed remaining suffixes
    check; no unconditional row exclusion is made. -/
theorem semantic_24_2_3_of_six_suffixes
    (rest : ∀ B ∈ uncheckedAfter17, eval24 B = false) :
    ¬MinusRowRealizable 5 24 2 3 := by
  apply semantic_24_2_3_of_seven_suffixes
  intro B hB
  simp only [uncheckedSuffixes,List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact M2423Cut17.suffix17_false

#print axioms semantic_24_2_3_of_six_suffixes
end ShanDenseSemantics.FanoMinus.M2423
