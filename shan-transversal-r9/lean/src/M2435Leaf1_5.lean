import M2435Pin1_5
import M2435Leaf1_5_0
import M2435Leaf1_5_1
import M2435Leaf1_5_2
import M2435Leaf1_5_3
import M2435Leaf1_5_4
import M2435Leaf1_5_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no1_5 : turboEval 5 q1_5 = false := by
  rw [← turboFrontier_correct 5 1,pin1_5]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_5_0,no1_5_1,no1_5_2,no1_5_3,no1_5_4,no1_5_5]
#print axioms no1_5
end ShanDenseSemantics.FanoMinus.M2435N
