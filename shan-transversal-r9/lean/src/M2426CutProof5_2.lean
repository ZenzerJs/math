import M2426CutPin5_2
import M2426CutProof5_2_0
import M2426CutProof5_2_1
import M2426CutProof5_2_2
import M2426CutProof5_2_3
import M2426CutProof5_2_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good5_2 : turboEval 5 st5_2 = false := by
  rw [← turboFrontier_correct 5 1,c5_2]
  simp only [List.any_cons,List.any_nil,good5_2_0,good5_2_1,good5_2_2,good5_2_3,good5_2_4,Bool.false_or]
#print axioms good5_2
end ShanDenseSemantics.FanoMinus.M2426Next
