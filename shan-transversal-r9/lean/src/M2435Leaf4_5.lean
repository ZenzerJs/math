import M2435Pin4_5
import M2435Leaf4_5_0
import M2435Leaf4_5_1
import M2435Leaf4_5_2
import M2435Leaf4_5_3
import M2435Leaf4_5_4
import M2435Leaf4_5_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no4_5 : turboEval 5 q4_5 = false := by
  rw [← turboFrontier_correct 5 1,pin4_5]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_5_0,no4_5_1,no4_5_2,no4_5_3,no4_5_4,no4_5_5]
#print axioms no4_5
end ShanDenseSemantics.FanoMinus.M2435N
