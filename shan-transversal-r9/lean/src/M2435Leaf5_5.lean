import M2435Pin5_5
import M2435Leaf5_5_0
import M2435Leaf5_5_1
import M2435Leaf5_5_2
import M2435Leaf5_5_3
import M2435Leaf5_5_4
import M2435Leaf5_5_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no5_5 : turboEval 5 q5_5 = false := by
  rw [← turboFrontier_correct 5 1,pin5_5]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no5_5_0,no5_5_1,no5_5_2,no5_5_3,no5_5_4,no5_5_5]
#print axioms no5_5
end ShanDenseSemantics.FanoMinus.M2435N
