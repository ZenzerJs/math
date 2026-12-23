import M2426CutPin1_3
import M2426CutProof1_3_0
import M2426CutProof1_3_1
import M2426CutProof1_3_2
import M2426CutProof1_3_3
import M2426CutProof1_3_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good1_3 : turboEval 5 st1_3 = false := by
  rw [← turboFrontier_correct 5 1,c1_3]
  simp only [List.any_cons,List.any_nil,good1_3_0,good1_3_1,good1_3_2,good1_3_3,good1_3_4,Bool.false_or]
#print axioms good1_3
end ShanDenseSemantics.FanoMinus.M2426Next
