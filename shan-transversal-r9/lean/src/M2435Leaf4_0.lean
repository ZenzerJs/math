import M2435Pin4_0
import M2435Leaf4_0_0
import M2435Leaf4_0_1
import M2435Leaf4_0_2
import M2435Leaf4_0_3
import M2435Leaf4_0_4
import M2435Leaf4_0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no4_0 : turboEval 5 q4_0 = false := by
  rw [← turboFrontier_correct 5 1,pin4_0]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_0_0,no4_0_1,no4_0_2,no4_0_3,no4_0_4,no4_0_5]
#print axioms no4_0
end ShanDenseSemantics.FanoMinus.M2435N
