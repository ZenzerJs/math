import M2423Cut06Pin06_1_0
import M2423Cut06Proof06_1_0_0
import M2423Cut06Proof06_1_0_1
import M2423Cut06Proof06_1_0_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut06
open ShanDenseSearch M2523 M2423Literal
theorem good06_1_0 : turboEval 5 st06_1_0 = false := by
  rw [← turboFrontier_correct 5 1,c06_1_0]
  simp only [List.any_cons,List.any_nil,good06_1_0_0,good06_1_0_1,good06_1_0_2,Bool.false_or]
#print axioms good06_1_0
end ShanDenseSemantics.FanoMinus.M2423Cut06
