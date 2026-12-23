import M2435Pin0_0
import M2435Leaf0_0_0
import M2435Leaf0_0_1
import M2435Leaf0_0_2
import M2435Leaf0_0_3
import M2435Leaf0_0_4
import M2435Leaf0_0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no0_0 : turboEval 5 q0_0 = false := by
  rw [← turboFrontier_correct 5 1,pin0_0]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no0_0_0,no0_0_1,no0_0_2,no0_0_3,no0_0_4,no0_0_5]
#print axioms no0_0
end ShanDenseSemantics.FanoMinus.M2435N
