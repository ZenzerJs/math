import M2435Pin0_3
import M2435Leaf0_3_0
import M2435Leaf0_3_1
import M2435Leaf0_3_2
import M2435Leaf0_3_3
import M2435Leaf0_3_4
import M2435Leaf0_3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no0_3 : turboEval 5 q0_3 = false := by
  rw [← turboFrontier_correct 5 1,pin0_3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no0_3_0,no0_3_1,no0_3_2,no0_3_3,no0_3_4,no0_3_5]
#print axioms no0_3
end ShanDenseSemantics.FanoMinus.M2435N
