import M2435Pin3_3
import M2435Leaf3_3_0
import M2435Leaf3_3_1
import M2435Leaf3_3_2
import M2435Leaf3_3_3
import M2435Leaf3_3_4
import M2435Leaf3_3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no3_3 : turboEval 5 q3_3 = false := by
  rw [← turboFrontier_correct 5 1,pin3_3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_3_0,no3_3_1,no3_3_2,no3_3_3,no3_3_4,no3_3_5]
#print axioms no3_3
end ShanDenseSemantics.FanoMinus.M2435N
