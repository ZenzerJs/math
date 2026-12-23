import M2426CutPin5
import M2426CutProof5_0
import M2426CutProof5_1
import M2426CutProof5_2
import M2426CutProof5_3
import M2426CutProof5_4
import M2426CutProof5_5
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good5 : turboEval 5 s5 = false := by
  rw [← turboFrontier_correct 5 1,c5]
  simp only [List.any_cons,List.any_nil,good5_0,good5_1,good5_2,good5_3,good5_4,good5_5,Bool.false_or]
#print axioms good5
end ShanDenseSemantics.FanoMinus.M2426Next
