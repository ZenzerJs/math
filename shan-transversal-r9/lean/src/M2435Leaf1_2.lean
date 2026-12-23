import M2435Pin1_2
import M2435Leaf1_2_0
import M2435Leaf1_2_1
import M2435Leaf1_2_2
import M2435Leaf1_2_3
import M2435Leaf1_2_4
import M2435Leaf1_2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no1_2 : turboEval 5 q1_2 = false := by
  rw [← turboFrontier_correct 5 1,pin1_2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_2_0,no1_2_1,no1_2_2,no1_2_3,no1_2_4,no1_2_5]
#print axioms no1_2
end ShanDenseSemantics.FanoMinus.M2435N
