import M2435Pin1_3
import M2435Leaf1_3_0
import M2435Leaf1_3_1
import M2435Leaf1_3_2
import M2435Leaf1_3_3
import M2435Leaf1_3_4
import M2435Leaf1_3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no1_3 : turboEval 5 q1_3 = false := by
  rw [← turboFrontier_correct 5 1,pin1_3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_3_0,no1_3_1,no1_3_2,no1_3_3,no1_3_4,no1_3_5]
#print axioms no1_3
end ShanDenseSemantics.FanoMinus.M2435N
