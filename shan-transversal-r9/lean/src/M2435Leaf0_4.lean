import M2435Pin0_4
import M2435Leaf0_4_0
import M2435Leaf0_4_1
import M2435Leaf0_4_2
import M2435Leaf0_4_3
import M2435Leaf0_4_4
import M2435Leaf0_4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no0_4 : turboEval 5 q0_4 = false := by
  rw [← turboFrontier_correct 5 1,pin0_4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no0_4_0,no0_4_1,no0_4_2,no0_4_3,no0_4_4,no0_4_5]
#print axioms no0_4
end ShanDenseSemantics.FanoMinus.M2435N
