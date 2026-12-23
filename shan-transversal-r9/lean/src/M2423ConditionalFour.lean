import M2423ConditionalSix
import M2423Cut04Negative
import M2423Cut10Negative
namespace ShanDenseSemantics.FanoMinus.M2423
open M2523 M2423Literal
def uncheckedAfter0410 : List (List Mask) := [lit2,lit3,lit6,lit15]
theorem uncheckedAfter0410_length : uncheckedAfter0410.length = 4 := rfl

theorem semantic_24_2_3_of_four_suffixes
    (rest : ∀ B ∈ uncheckedAfter0410, eval24 B = false) :
    ¬MinusRowRealizable 5 24 2 3 := by
  apply semantic_24_2_3_of_six_suffixes
  intro B hB
  simp only [uncheckedAfter17,List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact M2423Cut04.suffix04_false
  · exact rest _ (by decide +kernel)
  · exact M2423Cut10.suffix10_false
  · exact rest _ (by decide +kernel)

#print axioms semantic_24_2_3_of_four_suffixes
end ShanDenseSemantics.FanoMinus.M2423
