import M2526Pin0_1
import M2526L3_0_1_0
import M2526L3_0_1_1
import M2526L3_0_1_2
import M2526L3_0_1_3
import M2526L3_0_1_4
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem leaf0_1 : turboEval 5 t0_1 = false := by
  rw [← turboFrontier_correct 5 1,pin0_1]
  simp only [List.any_cons,List.any_nil,l3_0_1_0,l3_0_1_1,l3_0_1_2,l3_0_1_3,l3_0_1_4,Bool.false_or]
#print axioms leaf0_1
end ShanDenseSemantics.FanoMinus.M2526Next
