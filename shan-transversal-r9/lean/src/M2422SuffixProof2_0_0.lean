import M2422SuffixPin2_0_0
import M2422SuffixProof2_0_0_0
import M2422SuffixProof2_0_0_1
import M2422SuffixProof2_0_0_2
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good2_0_0 : turboEval 5 st2_0_0 = false := by
  rw [← turboFrontier_correct 5 1,c2_0_0]
  simp only [List.any_cons,List.any_nil,good2_0_0_0,good2_0_0_1,good2_0_0_2,Bool.false_or]
#print axioms good2_0_0
end ShanDenseSemantics.FanoMinus.M2422
