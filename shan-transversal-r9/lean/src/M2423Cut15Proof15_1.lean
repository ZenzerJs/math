import M2423Cut15Pin15_1
import M2423Cut15Proof15_1_0
import M2423Cut15Proof15_1_1
import M2423Cut15Proof15_1_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut15
open ShanDenseSearch M2523 M2423Literal
theorem good15_1 : turboEval 5 st15_1 = false := by
  rw [← turboFrontier_correct 5 1,c15_1]
  simp only [List.any_cons,List.any_nil,good15_1_0,good15_1_1,good15_1_2,Bool.false_or]
#print axioms good15_1
end ShanDenseSemantics.FanoMinus.M2423Cut15
