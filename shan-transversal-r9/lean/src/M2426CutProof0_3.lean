import M2426CutPin0_3
import M2426CutProof0_3_0
import M2426CutProof0_3_1
import M2426CutProof0_3_2
import M2426CutProof0_3_3
import M2426CutProof0_3_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good0_3 : turboEval 5 st0_3 = false := by
  rw [← turboFrontier_correct 5 1,c0_3]
  simp only [List.any_cons,List.any_nil,good0_3_0,good0_3_1,good0_3_2,good0_3_3,good0_3_4,Bool.false_or]
#print axioms good0_3
end ShanDenseSemantics.FanoMinus.M2426Next
