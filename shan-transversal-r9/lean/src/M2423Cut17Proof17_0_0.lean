import M2423Cut17Pin17_0_0
import M2423Cut17Proof17_0_0_0
import M2423Cut17Proof17_0_0_1
import M2423Cut17Proof17_0_0_2
namespace ShanDenseSemantics.FanoMinus.M2423Cut17
open ShanDenseSearch M2523 M2423Literal
theorem good17_0_0 : turboEval 5 st17_0_0 = false := by
  rw [← turboFrontier_correct 5 1,c17_0_0]
  simp only [List.any_cons,List.any_nil,good17_0_0_0,good17_0_0_1,good17_0_0_2,Bool.false_or]
#print axioms good17_0_0
end ShanDenseSemantics.FanoMinus.M2423Cut17
