import M2423Cut03Pin03_0_1
import M2423Cut03Proof03_0_1_0
import M2423Cut03Proof03_0_1_1
import M2423Cut03Proof03_0_1_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut03
open ShanDenseSearch M2523 M2423Literal
theorem good03_0_1 : turboEval 5 st03_0_1 = false := by
  rw [← turboFrontier_correct 5 1,c03_0_1]
  simp only [List.any_cons,List.any_nil,good03_0_1_0,good03_0_1_1,good03_0_1_2,Bool.false_or]
#print axioms good03_0_1
end ShanDenseSemantics.FanoMinus.M2423Cut03
