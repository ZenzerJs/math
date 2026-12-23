import M2423ConditionalFour
import M2423Cut06Negative
import M2423Cut15Negative
namespace ShanDenseSemantics.FanoMinus.M2423
open M2523 M2423Literal
def uncheckedAfter0615 : List (List Mask) := [lit2,lit3]
theorem uncheckedAfter0615_length : uncheckedAfter0615.length = 2 := rfl

theorem semantic_24_2_3_of_two_suffixes
    (rest : ∀ B ∈ uncheckedAfter0615, eval24 B = false) :
    ¬MinusRowRealizable 5 24 2 3 := by
  apply semantic_24_2_3_of_four_suffixes
  intro B hB
  simp only [uncheckedAfter0410,List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact M2423Cut06.suffix06_false
  · exact M2423Cut15.suffix15_false

#print axioms semantic_24_2_3_of_two_suffixes
end ShanDenseSemantics.FanoMinus.M2423
