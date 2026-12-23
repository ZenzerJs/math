import M2426CutPin4_4_2_1
import M2426CutProof4_4_2_1_0
import M2426CutProof4_4_2_1_1
import M2426CutProof4_4_2_1_2
import M2426CutProof4_4_2_1_3
import M2426CutProof4_4_2_1_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good4_4_2_1 : turboEval 5 st4_4_2_1 = false := by
  rw [← turboFrontier_correct 5 1,c4_4_2_1]
  simp only [List.any_cons,List.any_nil,good4_4_2_1_0,good4_4_2_1_1,good4_4_2_1_2,good4_4_2_1_3,good4_4_2_1_4,Bool.false_or]
#print axioms good4_4_2_1
end ShanDenseSemantics.FanoMinus.M2426Next
