import M2423Cut10Pin10_0_2
import M2423Cut10Proof10_0_2_0
import M2423Cut10Proof10_0_2_1
import M2423Cut10Proof10_0_2_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut10
open ShanDenseSearch M2523 M2423Literal
theorem good10_0_2 : turboEval 5 st10_0_2 = false := by
  rw [← turboFrontier_correct 5 1,c10_0_2]
  simp only [List.any_cons,List.any_nil,good10_0_2_0,good10_0_2_1,good10_0_2_2,Bool.false_or]
#print axioms good10_0_2
end ShanDenseSemantics.FanoMinus.M2423Cut10
