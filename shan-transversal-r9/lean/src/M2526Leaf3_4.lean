import M2526Pin3_4
import M2526L3_3_4_0
import M2526L3_3_4_1
import M2526L3_3_4_2
import M2526L3_3_4_3
import M2526L3_3_4_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf3_4 : turboEval 5 t3_4 = false := by
  rw [← turboFrontier_correct 5 1,pin3_4]
  simp only [List.any_cons,List.any_nil,l3_3_4_0,l3_3_4_1,l3_3_4_2,l3_3_4_3,l3_3_4_4,Bool.false_or]
#print axioms leaf3_4
end ShanDenseSemantics.FanoMinus.M2526Next
