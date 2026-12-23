import M2423Cut02Pin02_1_0_0
import M2423Cut02Proof02_1_0_0_0
import M2423Cut02Proof02_1_0_0_1
import M2423Cut02Proof02_1_0_0_2
import M2423Cut02Proof02_1_0_0_3
namespace ShanDenseSemantics.FanoMinus.M2423Cut02
open ShanDenseSearch M2523 M2423Literal
theorem good02_1_0_0 : turboEval 5 st02_1_0_0 = false := by
  rw [← turboFrontier_correct 5 1,c02_1_0_0]
  simp only [List.any_cons,List.any_nil,good02_1_0_0_0,good02_1_0_0_1,good02_1_0_0_2,good02_1_0_0_3,Bool.false_or]
#print axioms good02_1_0_0
end ShanDenseSemantics.FanoMinus.M2423Cut02
