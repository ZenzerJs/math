import M2526Pin3_0
import M2526L3_3_0_0
import M2526L3_3_0_1
import M2526L3_3_0_2
import M2526L3_3_0_3
import M2526L3_3_0_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf3_0 : turboEval 5 t3_0 = false := by
  rw [← turboFrontier_correct 5 1,pin3_0]
  simp only [List.any_cons,List.any_nil,l3_3_0_0,l3_3_0_1,l3_3_0_2,l3_3_0_3,l3_3_0_4,Bool.false_or]
#print axioms leaf3_0
end ShanDenseSemantics.FanoMinus.M2526Next
