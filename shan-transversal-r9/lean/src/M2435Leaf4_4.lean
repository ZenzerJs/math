import M2435Pin4_4
import M2435Leaf4_4_0
import M2435Leaf4_4_1
import M2435Leaf4_4_2
import M2435Leaf4_4_3
import M2435Leaf4_4_4
import M2435Leaf4_4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no4_4 : turboEval 5 q4_4 = false := by
  rw [← turboFrontier_correct 5 1,pin4_4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_4_0,no4_4_1,no4_4_2,no4_4_3,no4_4_4,no4_4_5]
#print axioms no4_4
end ShanDenseSemantics.FanoMinus.M2435N
