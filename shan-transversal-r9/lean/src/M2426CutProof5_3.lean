import M2426CutPin5_3
import M2426CutProof5_3_0
import M2426CutProof5_3_1
import M2426CutProof5_3_2
import M2426CutProof5_3_3
import M2426CutProof5_3_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good5_3 : turboEval 5 st5_3 = false := by
  rw [← turboFrontier_correct 5 1,c5_3]
  simp only [List.any_cons,List.any_nil,good5_3_0,good5_3_1,good5_3_2,good5_3_3,good5_3_4,Bool.false_or]
#print axioms good5_3
end ShanDenseSemantics.FanoMinus.M2426Next
