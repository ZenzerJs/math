import M2435Pin5_3
import M2435Leaf5_3_0
import M2435Leaf5_3_1
import M2435Leaf5_3_2
import M2435Leaf5_3_3
import M2435Leaf5_3_4
import M2435Leaf5_3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no5_3 : turboEval 5 q5_3 = false := by
  rw [← turboFrontier_correct 5 1,pin5_3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no5_3_0,no5_3_1,no5_3_2,no5_3_3,no5_3_4,no5_3_5]
#print axioms no5_3
end ShanDenseSemantics.FanoMinus.M2435N
