import M2426CutPin5_3_1_0
import M2426CutProof5_3_1_0_0
import M2426CutProof5_3_1_0_1
import M2426CutProof5_3_1_0_2
import M2426CutProof5_3_1_0_3
import M2426CutProof5_3_1_0_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good5_3_1_0 : turboEval 5 st5_3_1_0 = false := by
  rw [← turboFrontier_correct 5 1,c5_3_1_0]
  simp only [List.any_cons,List.any_nil,good5_3_1_0_0,good5_3_1_0_1,good5_3_1_0_2,good5_3_1_0_3,good5_3_1_0_4,Bool.false_or]
#print axioms good5_3_1_0
end ShanDenseSemantics.FanoMinus.M2426Next
