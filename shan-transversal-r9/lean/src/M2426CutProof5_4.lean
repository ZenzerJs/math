import M2426CutPin5_4
import M2426CutProof5_4_0
import M2426CutProof5_4_1
import M2426CutProof5_4_2
import M2426CutProof5_4_3
import M2426CutProof5_4_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good5_4 : turboEval 5 st5_4 = false := by
  rw [← turboFrontier_correct 5 1,c5_4]
  simp only [List.any_cons,List.any_nil,good5_4_0,good5_4_1,good5_4_2,good5_4_3,good5_4_4,Bool.false_or]
#print axioms good5_4
end ShanDenseSemantics.FanoMinus.M2426Next
