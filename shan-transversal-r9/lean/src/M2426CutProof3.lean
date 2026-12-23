import M2426CutPin3
import M2426CutProof3_0
import M2426CutProof3_1
import M2426CutProof3_2
import M2426CutProof3_3
import M2426CutProof3_4
import M2426CutProof3_5
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good3 : turboEval 5 s3 = false := by
  rw [← turboFrontier_correct 5 1,c3]
  simp only [List.any_cons,List.any_nil,good3_0,good3_1,good3_2,good3_3,good3_4,good3_5,Bool.false_or]
#print axioms good3
end ShanDenseSemantics.FanoMinus.M2426Next
