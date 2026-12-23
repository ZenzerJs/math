import M2435Pin5_1
import M2435Leaf5_1_0
import M2435Leaf5_1_1
import M2435Leaf5_1_2
import M2435Leaf5_1_3
import M2435Leaf5_1_4
import M2435Leaf5_1_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no5_1 : turboEval 5 q5_1 = false := by
  rw [← turboFrontier_correct 5 1,pin5_1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no5_1_0,no5_1_1,no5_1_2,no5_1_3,no5_1_4,no5_1_5]
#print axioms no5_1
end ShanDenseSemantics.FanoMinus.M2435N
