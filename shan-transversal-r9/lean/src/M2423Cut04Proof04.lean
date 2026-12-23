import M2423Cut04Pin04
import M2423Cut04Proof04_0
import M2423Cut04Proof04_1
import M2423Cut04Proof04_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut04
open ShanDenseSearch M2523 M2423Literal
theorem good04 : turboEval 5 init04 = false := by
  rw [← turboFrontier_correct 5 1,c04]
  simp only [List.any_cons,List.any_nil,good04_0,good04_1,good04_2,Bool.false_or]
#print axioms good04
end ShanDenseSemantics.FanoMinus.M2423Cut04
