import M2435Pin3_2
import M2435Leaf3_2_0
import M2435Leaf3_2_1
import M2435Leaf3_2_2
import M2435Leaf3_2_3
import M2435Leaf3_2_4
import M2435Leaf3_2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no3_2 : turboEval 5 q3_2 = false := by
  rw [← turboFrontier_correct 5 1,pin3_2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_2_0,no3_2_1,no3_2_2,no3_2_3,no3_2_4,no3_2_5]
#print axioms no3_2
end ShanDenseSemantics.FanoMinus.M2435N
