import M2423Cut03Pin03
import M2423Cut03Proof03_0
import M2423Cut03Proof03_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut03
open ShanDenseSearch M2523 M2423Literal
theorem good03 : turboEval 5 init03 = false := by
  rw [← turboFrontier_correct 5 1,c03]
  simp only [List.any_cons,List.any_nil,good03_0,good03_1,Bool.false_or]
#print axioms good03
end ShanDenseSemantics.FanoMinus.M2423Cut03
