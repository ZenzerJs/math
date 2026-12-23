import M2423Cut02Pin02
import M2423Cut02Proof02_0
import M2423Cut02Proof02_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut02
open ShanDenseSearch M2523 M2423Literal
theorem good02 : turboEval 5 init02 = false := by
  rw [← turboFrontier_correct 5 1,c02]
  simp only [List.any_cons,List.any_nil,good02_0,good02_1,Bool.false_or]
#print axioms good02
end ShanDenseSemantics.FanoMinus.M2423Cut02
