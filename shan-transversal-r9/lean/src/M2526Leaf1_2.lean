import M2526Pin1_2
import M2526L3_1_2_0
import M2526L3_1_2_1
import M2526L3_1_2_2
import M2526L3_1_2_3
import M2526L3_1_2_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf1_2 : turboEval 5 t1_2 = false := by
  rw [← turboFrontier_correct 5 1,pin1_2]
  simp only [List.any_cons,List.any_nil,l3_1_2_0,l3_1_2_1,l3_1_2_2,l3_1_2_3,l3_1_2_4,Bool.false_or]
#print axioms leaf1_2
end ShanDenseSemantics.FanoMinus.M2526Next
