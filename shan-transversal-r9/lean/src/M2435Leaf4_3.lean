import M2435Pin4_3
import M2435Leaf4_3_0
import M2435Leaf4_3_1
import M2435Leaf4_3_2
import M2435Leaf4_3_3
import M2435Leaf4_3_4
import M2435Leaf4_3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no4_3 : turboEval 5 q4_3 = false := by
  rw [← turboFrontier_correct 5 1,pin4_3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_3_0,no4_3_1,no4_3_2,no4_3_3,no4_3_4,no4_3_5]
#print axioms no4_3
end ShanDenseSemantics.FanoMinus.M2435N
