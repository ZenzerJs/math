import M2423Cut10Pin10_1_1
import M2423Cut10Proof10_1_1_0
import M2423Cut10Proof10_1_1_1
import M2423Cut10Proof10_1_1_2
import M2423Cut10Proof10_1_1_3
namespace ShanDenseSemantics.FanoMinus.M2423Cut10
open ShanDenseSearch M2523 M2423Literal
theorem good10_1_1 : turboEval 5 st10_1_1 = false := by
  rw [← turboFrontier_correct 5 1,c10_1_1]
  simp only [List.any_cons,List.any_nil,good10_1_1_0,good10_1_1_1,good10_1_1_2,good10_1_1_3,Bool.false_or]
#print axioms good10_1_1
end ShanDenseSemantics.FanoMinus.M2423Cut10
