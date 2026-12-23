import M2423Cut06Pin06
import M2423Cut06Proof06_0
import M2423Cut06Proof06_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut06
open ShanDenseSearch M2523 M2423Literal
theorem good06 : turboEval 5 init06 = false := by
  rw [← turboFrontier_correct 5 1,c06]
  simp only [List.any_cons,List.any_nil,good06_0,good06_1,Bool.false_or]
#print axioms good06
end ShanDenseSemantics.FanoMinus.M2423Cut06
