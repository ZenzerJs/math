import M2435Pin3_4
import M2435Leaf3_4_0
import M2435Leaf3_4_1
import M2435Leaf3_4_2
import M2435Leaf3_4_3
import M2435Leaf3_4_4
import M2435Leaf3_4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no3_4 : turboEval 5 q3_4 = false := by
  rw [← turboFrontier_correct 5 1,pin3_4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_4_0,no3_4_1,no3_4_2,no3_4_3,no3_4_4,no3_4_5]
#print axioms no3_4
end ShanDenseSemantics.FanoMinus.M2435N
