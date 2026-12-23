import M2435Pin3_5
import M2435Leaf3_5_0
import M2435Leaf3_5_1
import M2435Leaf3_5_2
import M2435Leaf3_5_3
import M2435Leaf3_5_4
import M2435Leaf3_5_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no3_5 : turboEval 5 q3_5 = false := by
  rw [← turboFrontier_correct 5 1,pin3_5]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_5_0,no3_5_1,no3_5_2,no3_5_3,no3_5_4,no3_5_5]
#print axioms no3_5
end ShanDenseSemantics.FanoMinus.M2435N
