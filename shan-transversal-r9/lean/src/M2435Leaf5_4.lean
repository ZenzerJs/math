import M2435Pin5_4
import M2435Leaf5_4_0
import M2435Leaf5_4_1
import M2435Leaf5_4_2
import M2435Leaf5_4_3
import M2435Leaf5_4_4
import M2435Leaf5_4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no5_4 : turboEval 5 q5_4 = false := by
  rw [← turboFrontier_correct 5 1,pin5_4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no5_4_0,no5_4_1,no5_4_2,no5_4_3,no5_4_4,no5_4_5]
#print axioms no5_4
end ShanDenseSemantics.FanoMinus.M2435N
