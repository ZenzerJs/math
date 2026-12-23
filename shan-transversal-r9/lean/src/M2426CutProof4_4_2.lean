import M2426CutPin4_4_2
import M2426CutProof4_4_2_0
import M2426CutProof4_4_2_1
import M2426CutProof4_4_2_2
import M2426CutProof4_4_2_3
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good4_4_2 : turboEval 5 st4_4_2 = false := by
  rw [← turboFrontier_correct 5 1,c4_4_2]
  simp only [List.any_cons,List.any_nil,good4_4_2_0,good4_4_2_1,good4_4_2_2,good4_4_2_3,Bool.false_or]
#print axioms good4_4_2
end ShanDenseSemantics.FanoMinus.M2426Next
