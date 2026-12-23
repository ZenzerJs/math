import M2426CutPin4_2
import M2426CutProof4_2_0
import M2426CutProof4_2_1
import M2426CutProof4_2_2
import M2426CutProof4_2_3
import M2426CutProof4_2_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good4_2 : turboEval 5 st4_2 = false := by
  rw [← turboFrontier_correct 5 1,c4_2]
  simp only [List.any_cons,List.any_nil,good4_2_0,good4_2_1,good4_2_2,good4_2_3,good4_2_4,Bool.false_or]
#print axioms good4_2
end ShanDenseSemantics.FanoMinus.M2426Next
