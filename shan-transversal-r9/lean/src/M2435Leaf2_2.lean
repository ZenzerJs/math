import M2435Pin2_2
import M2435Leaf2_2_0
import M2435Leaf2_2_1
import M2435Leaf2_2_2
import M2435Leaf2_2_3
import M2435Leaf2_2_4
import M2435Leaf2_2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no2_2 : turboEval 5 q2_2 = false := by
  rw [← turboFrontier_correct 5 1,pin2_2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_2_0,no2_2_1,no2_2_2,no2_2_3,no2_2_4,no2_2_5]
#print axioms no2_2
end ShanDenseSemantics.FanoMinus.M2435N
