import M2423Cut04Pin04_1
import M2423Cut04Proof04_1_0
import M2423Cut04Proof04_1_1
import M2423Cut04Proof04_1_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut04
open ShanDenseSearch M2523 M2423Literal
theorem good04_1 : turboEval 5 st04_1 = false := by
  rw [← turboFrontier_correct 5 1,c04_1]
  simp only [List.any_cons,List.any_nil,good04_1_0,good04_1_1,good04_1_2,Bool.false_or]
#print axioms good04_1
end ShanDenseSemantics.FanoMinus.M2423Cut04
