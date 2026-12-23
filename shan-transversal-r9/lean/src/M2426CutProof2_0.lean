import M2426CutPin2_0
import M2426CutProof2_0_0
import M2426CutProof2_0_1
import M2426CutProof2_0_2
import M2426CutProof2_0_3
import M2426CutProof2_0_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good2_0 : turboEval 5 st2_0 = false := by
  rw [← turboFrontier_correct 5 1,c2_0]
  simp only [List.any_cons,List.any_nil,good2_0_0,good2_0_1,good2_0_2,good2_0_3,good2_0_4,Bool.false_or]
#print axioms good2_0
end ShanDenseSemantics.FanoMinus.M2426Next
