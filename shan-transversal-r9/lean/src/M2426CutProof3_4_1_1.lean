import M2426CutPin3_4_1_1
import M2426CutProof3_4_1_1_0
import M2426CutProof3_4_1_1_1
import M2426CutProof3_4_1_1_2
import M2426CutProof3_4_1_1_3
import M2426CutProof3_4_1_1_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good3_4_1_1 : turboEval 5 st3_4_1_1 = false := by
  rw [← turboFrontier_correct 5 1,c3_4_1_1]
  simp only [List.any_cons,List.any_nil,good3_4_1_1_0,good3_4_1_1_1,good3_4_1_1_2,good3_4_1_1_3,good3_4_1_1_4,Bool.false_or]
#print axioms good3_4_1_1
end ShanDenseSemantics.FanoMinus.M2426Next
