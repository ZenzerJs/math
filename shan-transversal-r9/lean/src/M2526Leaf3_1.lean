import M2526Pin3_1
import M2526L3_3_1_0
import M2526L3_3_1_1
import M2526L3_3_1_2
import M2526L3_3_1_3
import M2526L3_3_1_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf3_1 : turboEval 5 t3_1 = false := by
  rw [← turboFrontier_correct 5 1,pin3_1]
  simp only [List.any_cons,List.any_nil,l3_3_1_0,l3_3_1_1,l3_3_1_2,l3_3_1_3,l3_3_1_4,Bool.false_or]
#print axioms leaf3_1
end ShanDenseSemantics.FanoMinus.M2526Next
