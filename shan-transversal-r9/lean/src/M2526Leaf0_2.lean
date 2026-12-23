import M2526Pin0_2
import M2526L3_0_2_0
import M2526L3_0_2_1
import M2526L3_0_2_2
import M2526L3_0_2_3
import M2526L3_0_2_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf0_2 : turboEval 5 t0_2 = false := by
  rw [← turboFrontier_correct 5 1,pin0_2]
  simp only [List.any_cons,List.any_nil,l3_0_2_0,l3_0_2_1,l3_0_2_2,l3_0_2_3,l3_0_2_4,Bool.false_or]
#print axioms leaf0_2
end ShanDenseSemantics.FanoMinus.M2526Next
