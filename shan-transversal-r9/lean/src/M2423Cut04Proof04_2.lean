import M2423Cut04Pin04_2
import M2423Cut04Proof04_2_0
import M2423Cut04Proof04_2_1
import M2423Cut04Proof04_2_2
import M2423Cut04Proof04_2_3
namespace ShanDenseSemantics.FanoMinus.M2423Cut04
open ShanDenseSearch M2523 M2423Literal
theorem good04_2 : turboEval 5 st04_2 = false := by
  rw [← turboFrontier_correct 5 1,c04_2]
  simp only [List.any_cons,List.any_nil,good04_2_0,good04_2_1,good04_2_2,good04_2_3,Bool.false_or]
#print axioms good04_2
end ShanDenseSemantics.FanoMinus.M2423Cut04
