import M2435Pin2_0
import M2435Leaf2_0_0
import M2435Leaf2_0_1
import M2435Leaf2_0_2
import M2435Leaf2_0_3
import M2435Leaf2_0_4
import M2435Leaf2_0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem no2_0 : turboEval 5 q2_0 = false := by
  rw [← turboFrontier_correct 5 1,pin2_0]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_0_0,no2_0_1,no2_0_2,no2_0_3,no2_0_4,no2_0_5]
#print axioms no2_0
end ShanDenseSemantics.FanoMinus.M2435N
