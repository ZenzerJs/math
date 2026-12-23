import M2435Pin4_1
import M2435Leaf4_1_0
import M2435Leaf4_1_1
import M2435Leaf4_1_2
import M2435Leaf4_1_3
import M2435Leaf4_1_4
import M2435Leaf4_1_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no4_1 : turboEval 5 q4_1 = false := by
  rw [← turboFrontier_correct 5 1,pin4_1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_1_0,no4_1_1,no4_1_2,no4_1_3,no4_1_4,no4_1_5]
#print axioms no4_1
end ShanDenseSemantics.FanoMinus.M2435N
