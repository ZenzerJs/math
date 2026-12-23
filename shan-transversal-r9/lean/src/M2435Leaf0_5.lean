import M2435Pin0_5
import M2435Leaf0_5_0
import M2435Leaf0_5_1
import M2435Leaf0_5_2
import M2435Leaf0_5_3
import M2435Leaf0_5_4
import M2435Leaf0_5_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no0_5 : turboEval 5 q0_5 = false := by
  rw [← turboFrontier_correct 5 1,pin0_5]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no0_5_0,no0_5_1,no0_5_2,no0_5_3,no0_5_4,no0_5_5]
#print axioms no0_5
end ShanDenseSemantics.FanoMinus.M2435N
