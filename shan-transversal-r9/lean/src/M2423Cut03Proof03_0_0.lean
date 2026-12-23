import M2423Cut03Pin03_0_0
import M2423Cut03Proof03_0_0_0
import M2423Cut03Proof03_0_0_1
import M2423Cut03Proof03_0_0_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut03
open ShanDenseSearch M2523 M2423Literal
theorem good03_0_0 : turboEval 5 st03_0_0 = false := by
  rw [← turboFrontier_correct 5 1,c03_0_0]
  simp only [List.any_cons,List.any_nil,good03_0_0_0,good03_0_0_1,good03_0_0_2,Bool.false_or]
#print axioms good03_0_0
end ShanDenseSemantics.FanoMinus.M2423Cut03
