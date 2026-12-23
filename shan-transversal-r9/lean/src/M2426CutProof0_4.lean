import M2426CutPin0_4
import M2426CutProof0_4_0
import M2426CutProof0_4_1
import M2426CutProof0_4_2
import M2426CutProof0_4_3
import M2426CutProof0_4_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good0_4 : turboEval 5 st0_4 = false := by
  rw [← turboFrontier_correct 5 1,c0_4]
  simp only [List.any_cons,List.any_nil,good0_4_0,good0_4_1,good0_4_2,good0_4_3,good0_4_4,Bool.false_or]
#print axioms good0_4
end ShanDenseSemantics.FanoMinus.M2426Next
