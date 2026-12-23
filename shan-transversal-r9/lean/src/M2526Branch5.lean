import M2526Base5
import M2526Leaf5_0
import M2526Leaf5_1
import M2526Leaf5_2
import M2526Leaf5_3
import M2526Leaf5_4
import M2526Leaf5_5
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem branch5 : turboEval 5 s5 = false := by
  rw [← turboFrontier_correct 5 1,pin5]
  simp only [List.any_cons,List.any_nil,leaf5_0,leaf5_1,leaf5_2,leaf5_3,leaf5_4,leaf5_5,Bool.false_or]
#print axioms branch5
end ShanDenseSemantics.FanoMinus.M2526Next
