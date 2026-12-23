import M2435Pin3_1
import M2435Leaf3_1_0
import M2435Leaf3_1_1
import M2435Leaf3_1_2
import M2435Leaf3_1_3
import M2435Leaf3_1_4
import M2435Leaf3_1_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no3_1 : turboEval 5 q3_1 = false := by
  rw [← turboFrontier_correct 5 1,pin3_1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_1_0,no3_1_1,no3_1_2,no3_1_3,no3_1_4,no3_1_5]
#print axioms no3_1
end ShanDenseSemantics.FanoMinus.M2435N
