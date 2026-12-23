import M2435Pin1_4
import M2435Leaf1_4_0
import M2435Leaf1_4_1
import M2435Leaf1_4_2
import M2435Leaf1_4_3
import M2435Leaf1_4_4
import M2435Leaf1_4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no1_4 : turboEval 5 q1_4 = false := by
  rw [← turboFrontier_correct 5 1,pin1_4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_4_0,no1_4_1,no1_4_2,no1_4_3,no1_4_4,no1_4_5]
#print axioms no1_4
end ShanDenseSemantics.FanoMinus.M2435N
