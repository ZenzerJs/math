import M2426CutPin2_3
import M2426CutProof2_3_0
import M2426CutProof2_3_1
import M2426CutProof2_3_2
import M2426CutProof2_3_3
import M2426CutProof2_3_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good2_3 : turboEval 5 st2_3 = false := by
  rw [← turboFrontier_correct 5 1,c2_3]
  simp only [List.any_cons,List.any_nil,good2_3_0,good2_3_1,good2_3_2,good2_3_3,good2_3_4,Bool.false_or]
#print axioms good2_3
end ShanDenseSemantics.FanoMinus.M2426Next
