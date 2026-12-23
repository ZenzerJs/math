import M2435Pin1_1
import M2435Leaf1_1_0
import M2435Leaf1_1_1
import M2435Leaf1_1_2
import M2435Leaf1_1_3
import M2435Leaf1_1_4
import M2435Leaf1_1_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no1_1 : turboEval 5 q1_1 = false := by
  rw [← turboFrontier_correct 5 1,pin1_1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_1_0,no1_1_1,no1_1_2,no1_1_3,no1_1_4,no1_1_5]
#print axioms no1_1
end ShanDenseSemantics.FanoMinus.M2435N
