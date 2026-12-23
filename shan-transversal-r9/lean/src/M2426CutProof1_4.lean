import M2426CutPin1_4
import M2426CutProof1_4_0
import M2426CutProof1_4_1
import M2426CutProof1_4_2
import M2426CutProof1_4_3
import M2426CutProof1_4_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good1_4 : turboEval 5 st1_4 = false := by
  rw [← turboFrontier_correct 5 1,c1_4]
  simp only [List.any_cons,List.any_nil,good1_4_0,good1_4_1,good1_4_2,good1_4_3,good1_4_4,Bool.false_or]
#print axioms good1_4
end ShanDenseSemantics.FanoMinus.M2426Next
