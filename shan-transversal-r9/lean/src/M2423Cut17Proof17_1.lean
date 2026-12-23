import M2423Cut17Pin17_1
import M2423Cut17Proof17_1_0
import M2423Cut17Proof17_1_1
import M2423Cut17Proof17_1_2
import M2423Cut17Proof17_1_3
namespace ShanDenseSemantics.FanoMinus.M2423Cut17
open ShanDenseSearch M2523 M2423Literal
theorem good17_1 : turboEval 5 st17_1 = false := by
  rw [← turboFrontier_correct 5 1,c17_1]
  simp only [List.any_cons,List.any_nil,good17_1_0,good17_1_1,good17_1_2,good17_1_3,Bool.false_or]
#print axioms good17_1
end ShanDenseSemantics.FanoMinus.M2423Cut17
