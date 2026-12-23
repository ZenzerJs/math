import M2426CutPin3_2
import M2426CutProof3_2_0
import M2426CutProof3_2_1
import M2426CutProof3_2_2
import M2426CutProof3_2_3
import M2426CutProof3_2_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good3_2 : turboEval 5 st3_2 = false := by
  rw [← turboFrontier_correct 5 1,c3_2]
  simp only [List.any_cons,List.any_nil,good3_2_0,good3_2_1,good3_2_2,good3_2_3,good3_2_4,Bool.false_or]
#print axioms good3_2
end ShanDenseSemantics.FanoMinus.M2426Next
