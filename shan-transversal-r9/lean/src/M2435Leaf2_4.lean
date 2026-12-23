import M2435Pin2_4
import M2435Leaf2_4_0
import M2435Leaf2_4_1
import M2435Leaf2_4_2
import M2435Leaf2_4_3
import M2435Leaf2_4_4
import M2435Leaf2_4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no2_4 : turboEval 5 q2_4 = false := by
  rw [← turboFrontier_correct 5 1,pin2_4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_4_0,no2_4_1,no2_4_2,no2_4_3,no2_4_4,no2_4_5]
#print axioms no2_4
end ShanDenseSemantics.FanoMinus.M2435N
