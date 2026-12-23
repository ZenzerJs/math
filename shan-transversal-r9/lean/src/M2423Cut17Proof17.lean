import M2423Cut17Pin17
import M2423Cut17Proof17_0
import M2423Cut17Proof17_1
namespace ShanDenseSemantics.FanoMinus.M2423Cut17
open ShanDenseSearch M2523 M2423Literal
theorem good17 : turboEval 5 init17 = false := by
  rw [← turboFrontier_correct 5 1,c17]
  simp only [List.any_cons,List.any_nil,good17_0,good17_1,Bool.false_or]
#print axioms good17
end ShanDenseSemantics.FanoMinus.M2423Cut17
