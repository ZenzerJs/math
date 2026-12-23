import M2423Cut17Pin17_0_1
import M2423Cut17Proof17_0_1_0
import M2423Cut17Proof17_0_1_1
import M2423Cut17Proof17_0_1_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut17
open ShanDenseSearch M2523 M2423Literal
theorem good17_0_1 : turboEval 5 st17_0_1 = false := by
  rw [← turboFrontier_correct 5 1,c17_0_1]
  simp only [List.any_cons,List.any_nil,good17_0_1_0,good17_0_1_1,good17_0_1_2,Bool.false_or]
#print axioms good17_0_1
end ShanDenseSemantics.FanoMinus.M2423Cut17
