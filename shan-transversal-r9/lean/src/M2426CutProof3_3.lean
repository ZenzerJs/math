import M2426CutPin3_3
import M2426CutProof3_3_0
import M2426CutProof3_3_1
import M2426CutProof3_3_2
import M2426CutProof3_3_3
import M2426CutProof3_3_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good3_3 : turboEval 5 st3_3 = false := by
  rw [← turboFrontier_correct 5 1,c3_3]
  simp only [List.any_cons,List.any_nil,good3_3_0,good3_3_1,good3_3_2,good3_3_3,good3_3_4,Bool.false_or]
#print axioms good3_3
end ShanDenseSemantics.FanoMinus.M2426Next
