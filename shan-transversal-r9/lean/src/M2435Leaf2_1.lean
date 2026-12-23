import M2435Pin2_1
import M2435Leaf2_1_0
import M2435Leaf2_1_1
import M2435Leaf2_1_2
import M2435Leaf2_1_3
import M2435Leaf2_1_4
import M2435Leaf2_1_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no2_1 : turboEval 5 q2_1 = false := by
  rw [← turboFrontier_correct 5 1,pin2_1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_1_0,no2_1_1,no2_1_2,no2_1_3,no2_1_4,no2_1_5]
#print axioms no2_1
end ShanDenseSemantics.FanoMinus.M2435N
