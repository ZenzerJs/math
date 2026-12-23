import M2426CutPin2_4
import M2426CutProof2_4_0
import M2426CutProof2_4_1
import M2426CutProof2_4_2
import M2426CutProof2_4_3
import M2426CutProof2_4_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good2_4 : turboEval 5 st2_4 = false := by
  rw [← turboFrontier_correct 5 1,c2_4]
  simp only [List.any_cons,List.any_nil,good2_4_0,good2_4_1,good2_4_2,good2_4_3,good2_4_4,Bool.false_or]
#print axioms good2_4
end ShanDenseSemantics.FanoMinus.M2426Next
