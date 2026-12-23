import M2526Pin5_3
import M2526L3_5_3_0
import M2526L3_5_3_1
import M2526L3_5_3_2
import M2526L3_5_3_3
import M2526L3_5_3_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf5_3 : turboEval 5 t5_3 = false := by
  rw [← turboFrontier_correct 5 1,pin5_3]
  simp only [List.any_cons,List.any_nil,l3_5_3_0,l3_5_3_1,l3_5_3_2,l3_5_3_3,l3_5_3_4,Bool.false_or]
#print axioms leaf5_3
end ShanDenseSemantics.FanoMinus.M2526Next
