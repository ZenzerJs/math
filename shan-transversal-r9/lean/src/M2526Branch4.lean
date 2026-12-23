import M2526Base4
import M2526Leaf4_0
import M2526Leaf4_1
import M2526Leaf4_2
import M2526Leaf4_3
import M2526Leaf4_4
import M2526Leaf4_5
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem branch4 : turboEval 5 s4 = false := by
  rw [← turboFrontier_correct 5 1,pin4]
  simp only [List.any_cons,List.any_nil,leaf4_0,leaf4_1,leaf4_2,leaf4_3,leaf4_4,leaf4_5,Bool.false_or]
#print axioms branch4
end ShanDenseSemantics.FanoMinus.M2526Next
