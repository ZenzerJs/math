import M2526Pin5_1
import M2526L3_5_1_0
import M2526L3_5_1_1
import M2526L3_5_1_2
import M2526L3_5_1_3
import M2526L3_5_1_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf5_1 : turboEval 5 t5_1 = false := by
  rw [← turboFrontier_correct 5 1,pin5_1]
  simp only [List.any_cons,List.any_nil,l3_5_1_0,l3_5_1_1,l3_5_1_2,l3_5_1_3,l3_5_1_4,Bool.false_or]
#print axioms leaf5_1
end ShanDenseSemantics.FanoMinus.M2526Next
