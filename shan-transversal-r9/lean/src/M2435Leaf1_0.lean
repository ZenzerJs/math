import M2435Pin1_0
import M2435Leaf1_0_0
import M2435Leaf1_0_1
import M2435Leaf1_0_2
import M2435Leaf1_0_3
import M2435Leaf1_0_4
import M2435Leaf1_0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no1_0 : turboEval 5 q1_0 = false := by
  rw [← turboFrontier_correct 5 1,pin1_0]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_0_0,no1_0_1,no1_0_2,no1_0_3,no1_0_4,no1_0_5]
#print axioms no1_0
end ShanDenseSemantics.FanoMinus.M2435N
