import M2426CutPin3_0
import M2426CutProof3_0_0
import M2426CutProof3_0_1
import M2426CutProof3_0_2
import M2426CutProof3_0_3
import M2426CutProof3_0_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good3_0 : turboEval 5 st3_0 = false := by
  rw [← turboFrontier_correct 5 1,c3_0]
  simp only [List.any_cons,List.any_nil,good3_0_0,good3_0_1,good3_0_2,good3_0_3,good3_0_4,Bool.false_or]
#print axioms good3_0
end ShanDenseSemantics.FanoMinus.M2426Next
