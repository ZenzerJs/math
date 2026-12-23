import M2426CutPin0_2
import M2426CutProof0_2_0
import M2426CutProof0_2_1
import M2426CutProof0_2_2
import M2426CutProof0_2_3
import M2426CutProof0_2_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good0_2 : turboEval 5 st0_2 = false := by
  rw [← turboFrontier_correct 5 1,c0_2]
  simp only [List.any_cons,List.any_nil,good0_2_0,good0_2_1,good0_2_2,good0_2_3,good0_2_4,Bool.false_or]
#print axioms good0_2
end ShanDenseSemantics.FanoMinus.M2426Next
