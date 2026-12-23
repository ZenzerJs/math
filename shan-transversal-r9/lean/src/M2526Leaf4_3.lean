import M2526Pin4_3
import M2526L3_4_3_0
import M2526L3_4_3_1
import M2526L3_4_3_2
import M2526L3_4_3_3
import M2526L3_4_3_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf4_3 : turboEval 5 t4_3 = false := by
  rw [← turboFrontier_correct 5 1,pin4_3]
  simp only [List.any_cons,List.any_nil,l3_4_3_0,l3_4_3_1,l3_4_3_2,l3_4_3_3,l3_4_3_4,Bool.false_or]
#print axioms leaf4_3
end ShanDenseSemantics.FanoMinus.M2526Next
