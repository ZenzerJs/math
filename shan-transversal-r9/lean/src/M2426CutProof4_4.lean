import M2426CutPin4_4
import M2426CutProof4_4_0
import M2426CutProof4_4_1
import M2426CutProof4_4_2
import M2426CutProof4_4_3
import M2426CutProof4_4_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good4_4 : turboEval 5 st4_4 = false := by
  rw [← turboFrontier_correct 5 1,c4_4]
  simp only [List.any_cons,List.any_nil,good4_4_0,good4_4_1,good4_4_2,good4_4_3,good4_4_4,Bool.false_or]
#print axioms good4_4
end ShanDenseSemantics.FanoMinus.M2426Next
