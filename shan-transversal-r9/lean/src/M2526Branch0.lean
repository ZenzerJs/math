import M2526Base0
import M2526Leaf0_0
import M2526Leaf0_1
import M2526Leaf0_2
import M2526Leaf0_3
import M2526Leaf0_4
import M2526Leaf0_5
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem branch0 : turboEval 5 s0 = false := by
  rw [← turboFrontier_correct 5 1,pin0]
  simp only [List.any_cons,List.any_nil,leaf0_0,leaf0_1,leaf0_2,leaf0_3,leaf0_4,leaf0_5,Bool.false_or]
#print axioms branch0
end ShanDenseSemantics.FanoMinus.M2526Next
