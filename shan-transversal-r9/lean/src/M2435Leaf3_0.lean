import M2435Pin3_0
import M2435Leaf3_0_0
import M2435Leaf3_0_1
import M2435Leaf3_0_2
import M2435Leaf3_0_3
import M2435Leaf3_0_4
import M2435Leaf3_0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no3_0 : turboEval 5 q3_0 = false := by
  rw [← turboFrontier_correct 5 1,pin3_0]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_0_0,no3_0_1,no3_0_2,no3_0_3,no3_0_4,no3_0_5]
#print axioms no3_0
end ShanDenseSemantics.FanoMinus.M2435N
