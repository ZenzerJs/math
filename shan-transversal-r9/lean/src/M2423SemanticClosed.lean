import M2423ConditionalTwo
import M2423Cut03Negative
import M2423Cut02Negative
namespace ShanDenseSemantics.FanoMinus.M2423
open M2523 M2423Literal
theorem five_row_24_2_3_semantic : ¬MinusRowRealizable 5 24 2 3 := by
  apply semantic_24_2_3_of_two_suffixes
  intro B hB
  simp only [uncheckedAfter0615,List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with rfl | rfl
  · exact M2423Cut02.suffix02_false
  · exact M2423Cut03.suffix03_false

#print axioms five_row_24_2_3_semantic
end ShanDenseSemantics.FanoMinus.M2423
