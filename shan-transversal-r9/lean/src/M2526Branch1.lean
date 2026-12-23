import M2526Base1
import M2526Leaf1_0
import M2526Leaf1_1
import M2526Leaf1_2
import M2526Leaf1_3
import M2526Leaf1_4
import M2526Leaf1_5
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem branch1 : turboEval 5 s1 = false := by
  rw [← turboFrontier_correct 5 1,pin1]
  simp only [List.any_cons,List.any_nil,leaf1_0,leaf1_1,leaf1_2,leaf1_3,leaf1_4,leaf1_5,Bool.false_or]
#print axioms branch1
end ShanDenseSemantics.FanoMinus.M2526Next
