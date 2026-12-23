import M2526Pin5_4
import M2526L3_5_4_0
import M2526L3_5_4_1
import M2526L3_5_4_2
import M2526L3_5_4_3
import M2526L3_5_4_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf5_4 : turboEval 5 t5_4 = false := by
  rw [← turboFrontier_correct 5 1,pin5_4]
  simp only [List.any_cons,List.any_nil,l3_5_4_0,l3_5_4_1,l3_5_4_2,l3_5_4_3,l3_5_4_4,Bool.false_or]
#print axioms leaf5_4
end ShanDenseSemantics.FanoMinus.M2526Next
