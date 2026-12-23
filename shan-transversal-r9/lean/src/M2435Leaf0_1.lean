import M2435Pin0_1
import M2435Leaf0_1_0
import M2435Leaf0_1_1
import M2435Leaf0_1_2
import M2435Leaf0_1_3
import M2435Leaf0_1_4
import M2435Leaf0_1_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no0_1 : turboEval 5 q0_1 = false := by
  rw [← turboFrontier_correct 5 1,pin0_1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no0_1_0,no0_1_1,no0_1_2,no0_1_3,no0_1_4,no0_1_5]
#print axioms no0_1
end ShanDenseSemantics.FanoMinus.M2435N
