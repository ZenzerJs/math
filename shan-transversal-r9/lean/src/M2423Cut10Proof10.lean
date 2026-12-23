import M2423Cut10Pin10
import M2423Cut10Proof10_0
import M2423Cut10Proof10_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut10
open ShanDenseSearch M2523 M2423Literal
theorem good10 : turboEval 5 init10 = false := by
  rw [← turboFrontier_correct 5 1,c10]
  simp only [List.any_cons,List.any_nil,good10_0,good10_1,Bool.false_or]
#print axioms good10
end ShanDenseSemantics.FanoMinus.M2423Cut10
