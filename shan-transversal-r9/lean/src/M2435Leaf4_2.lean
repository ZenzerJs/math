import M2435Pin4_2
import M2435Leaf4_2_0
import M2435Leaf4_2_1
import M2435Leaf4_2_2
import M2435Leaf4_2_3
import M2435Leaf4_2_4
import M2435Leaf4_2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no4_2 : turboEval 5 q4_2 = false := by
  rw [← turboFrontier_correct 5 1,pin4_2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_2_0,no4_2_1,no4_2_2,no4_2_3,no4_2_4,no4_2_5]
#print axioms no4_2
end ShanDenseSemantics.FanoMinus.M2435N
