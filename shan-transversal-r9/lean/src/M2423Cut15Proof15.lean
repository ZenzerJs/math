import M2423Cut15Pin15
import M2423Cut15Proof15_0
import M2423Cut15Proof15_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut15
open ShanDenseSearch M2523 M2423Literal
theorem good15 : turboEval 5 init15 = false := by
  rw [← turboFrontier_correct 5 1,c15]
  simp only [List.any_cons,List.any_nil,good15_0,good15_1,Bool.false_or]
#print axioms good15
end ShanDenseSemantics.FanoMinus.M2423Cut15
