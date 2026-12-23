import M2426CutPin2
import M2426CutProof2_0
import M2426CutProof2_1
import M2426CutProof2_2
import M2426CutProof2_3
import M2426CutProof2_4
import M2426CutProof2_5
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem good2 : turboEval 5 s2 = false := by
  rw [← turboFrontier_correct 5 1,c2]
  simp only [List.any_cons,List.any_nil,good2_0,good2_1,good2_2,good2_3,good2_4,good2_5,Bool.false_or]
#print axioms good2
end ShanDenseSemantics.FanoMinus.M2426Next
