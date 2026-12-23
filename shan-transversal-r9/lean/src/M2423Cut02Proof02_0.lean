import M2423Cut02Pin02_0
import M2423Cut02Proof02_0_0
import M2423Cut02Proof02_0_1
import M2423Cut02Proof02_0_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut02
open ShanDenseSearch M2523 M2423Literal
theorem good02_0 : turboEval 5 st02_0 = false := by
  rw [← turboFrontier_correct 5 1,c02_0]
  simp only [List.any_cons,List.any_nil,good02_0_0,good02_0_1,good02_0_2,Bool.false_or]
#print axioms good02_0
end ShanDenseSemantics.FanoMinus.M2423Cut02
