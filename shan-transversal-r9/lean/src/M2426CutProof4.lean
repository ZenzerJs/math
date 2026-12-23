import M2426CutPin4
import M2426CutProof4_0
import M2426CutProof4_1
import M2426CutProof4_2
import M2426CutProof4_3
import M2426CutProof4_4
import M2426CutProof4_5
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good4 : turboEval 5 s4 = false := by
  rw [← turboFrontier_correct 5 1,c4]
  simp only [List.any_cons,List.any_nil,good4_0,good4_1,good4_2,good4_3,good4_4,good4_5,Bool.false_or]
#print axioms good4
end ShanDenseSemantics.FanoMinus.M2426Next
