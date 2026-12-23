import M2435Pin2_3
import M2435Leaf2_3_0
import M2435Leaf2_3_1
import M2435Leaf2_3_2
import M2435Leaf2_3_3
import M2435Leaf2_3_4
import M2435Leaf2_3_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no2_3 : turboEval 5 q2_3 = false := by
  rw [← turboFrontier_correct 5 1,pin2_3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_3_0,no2_3_1,no2_3_2,no2_3_3,no2_3_4,no2_3_5]
#print axioms no2_3
end ShanDenseSemantics.FanoMinus.M2435N
