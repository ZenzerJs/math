import M2423Cut03Pin03_1
import M2423Cut03Proof03_1_0
import M2423Cut03Proof03_1_1
import M2423Cut03Proof03_1_2
import M2423Cut03Proof03_1_3
namespace ShanDenseSemantics.FanoMinus.M2423Cut03
open ShanDenseSearch M2523 M2423Literal
theorem good03_1 : turboEval 5 st03_1 = false := by
  rw [← turboFrontier_correct 5 1,c03_1]
  simp only [List.any_cons,List.any_nil,good03_1_0,good03_1_1,good03_1_2,good03_1_3,Bool.false_or]
#print axioms good03_1
end ShanDenseSemantics.FanoMinus.M2423Cut03
