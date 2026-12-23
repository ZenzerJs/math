import M2435Pin5_0
import M2435Leaf5_0_0
import M2435Leaf5_0_1
import M2435Leaf5_0_2
import M2435Leaf5_0_3
import M2435Leaf5_0_4
import M2435Leaf5_0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no5_0 : turboEval 5 q5_0 = false := by
  rw [← turboFrontier_correct 5 1,pin5_0]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no5_0_0,no5_0_1,no5_0_2,no5_0_3,no5_0_4,no5_0_5]
#print axioms no5_0
end ShanDenseSemantics.FanoMinus.M2435N
