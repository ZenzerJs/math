import M2423Cut04Pin04_0
import M2423Cut04Proof04_0_0
import M2423Cut04Proof04_0_1
import M2423Cut04Proof04_0_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut04
open ShanDenseSearch M2523 M2423Literal
theorem good04_0 : turboEval 5 st04_0 = false := by
  rw [← turboFrontier_correct 5 1,c04_0]
  simp only [List.any_cons,List.any_nil,good04_0_0,good04_0_1,good04_0_2,Bool.false_or]
#print axioms good04_0
end ShanDenseSemantics.FanoMinus.M2423Cut04
