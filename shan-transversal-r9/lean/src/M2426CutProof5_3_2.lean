import M2426CutPin5_3_2
import M2426CutProof5_3_2_0
import M2426CutProof5_3_2_1
import M2426CutProof5_3_2_2
import M2426CutProof5_3_2_3
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good5_3_2 : turboEval 5 st5_3_2 = false := by
  rw [← turboFrontier_correct 5 1,c5_3_2]
  simp only [List.any_cons,List.any_nil,good5_3_2_0,good5_3_2_1,good5_3_2_2,good5_3_2_3,Bool.false_or]
#print axioms good5_3_2
end ShanDenseSemantics.FanoMinus.M2426Next
