import M2435Pin2_5
import M2435Leaf2_5_0
import M2435Leaf2_5_1
import M2435Leaf2_5_2
import M2435Leaf2_5_3
import M2435Leaf2_5_4
import M2435Leaf2_5_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no2_5 : turboEval 5 q2_5 = false := by
  rw [← turboFrontier_correct 5 1,pin2_5]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_5_0,no2_5_1,no2_5_2,no2_5_3,no2_5_4,no2_5_5]
#print axioms no2_5
end ShanDenseSemantics.FanoMinus.M2435N
