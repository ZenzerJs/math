import M2426CutPin1
import M2426CutProof1_0
import M2426CutProof1_1
import M2426CutProof1_2
import M2426CutProof1_3
import M2426CutProof1_4
import M2426CutProof1_5
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good1 : turboEval 5 s1 = false := by
  rw [← turboFrontier_correct 5 1,c1]
  simp only [List.any_cons,List.any_nil,good1_0,good1_1,good1_2,good1_3,good1_4,good1_5,Bool.false_or]
#print axioms good1
end ShanDenseSemantics.FanoMinus.M2426Next
