import M2435Pin5_2
import M2435Leaf5_2_0
import M2435Leaf5_2_1
import M2435Leaf5_2_2
import M2435Leaf5_2_3
import M2435Leaf5_2_4
import M2435Leaf5_2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no5_2 : turboEval 5 q5_2 = false := by
  rw [← turboFrontier_correct 5 1,pin5_2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no5_2_0,no5_2_1,no5_2_2,no5_2_3,no5_2_4,no5_2_5]
#print axioms no5_2
end ShanDenseSemantics.FanoMinus.M2435N
