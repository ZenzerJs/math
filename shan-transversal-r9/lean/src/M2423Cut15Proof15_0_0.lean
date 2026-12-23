import M2423Cut15Pin15_0_0
import M2423Cut15Proof15_0_0_0
import M2423Cut15Proof15_0_0_1
import M2423Cut15Proof15_0_0_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut15
open ShanDenseSearch M2523 M2423Literal
theorem good15_0_0 : turboEval 5 st15_0_0 = false := by
  rw [← turboFrontier_correct 5 1,c15_0_0]
  simp only [List.any_cons,List.any_nil,good15_0_0_0,good15_0_0_1,good15_0_0_2,Bool.false_or]
#print axioms good15_0_0
end ShanDenseSemantics.FanoMinus.M2423Cut15
