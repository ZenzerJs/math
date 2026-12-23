import M2423Cut02Pin02_1_0_1
import M2423Cut02Proof02_1_0_1_0
import M2423Cut02Proof02_1_0_1_1
import M2423Cut02Proof02_1_0_1_2
import M2423Cut02Proof02_1_0_1_3
namespace ShanDenseSemantics.FanoMinus.M2423Cut02
open ShanDenseSearch M2523 M2423Literal
theorem good02_1_0_1 : turboEval 5 st02_1_0_1 = false := by
  rw [← turboFrontier_correct 5 1,c02_1_0_1]
  simp only [List.any_cons,List.any_nil,good02_1_0_1_0,good02_1_0_1_1,good02_1_0_1_2,good02_1_0_1_3,Bool.false_or]
#print axioms good02_1_0_1
end ShanDenseSemantics.FanoMinus.M2423Cut02
