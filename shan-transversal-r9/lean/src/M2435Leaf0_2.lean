import M2435Pin0_2
import M2435Leaf0_2_0
import M2435Leaf0_2_1
import M2435Leaf0_2_2
import M2435Leaf0_2_3
import M2435Leaf0_2_4
import M2435Leaf0_2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no0_2 : turboEval 5 q0_2 = false := by
  rw [← turboFrontier_correct 5 1,pin0_2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no0_2_0,no0_2_1,no0_2_2,no0_2_3,no0_2_4,no0_2_5]
#print axioms no0_2
end ShanDenseSemantics.FanoMinus.M2435N
