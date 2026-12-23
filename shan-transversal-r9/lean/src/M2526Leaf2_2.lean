import M2526Pin2_2
import M2526L3_2_2_0
import M2526L3_2_2_1
import M2526L3_2_2_2
import M2526L3_2_2_3
import M2526L3_2_2_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf2_2 : turboEval 5 t2_2 = false := by
  rw [← turboFrontier_correct 5 1,pin2_2]
  simp only [List.any_cons,List.any_nil,l3_2_2_0,l3_2_2_1,l3_2_2_2,l3_2_2_3,l3_2_2_4,Bool.false_or]
#print axioms leaf2_2
end ShanDenseSemantics.FanoMinus.M2526Next
