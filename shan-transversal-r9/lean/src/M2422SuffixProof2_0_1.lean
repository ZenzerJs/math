import M2422SuffixPin2_0_1
import M2422SuffixProof2_0_1_0
import M2422SuffixProof2_0_1_1
import M2422SuffixProof2_0_1_2
import M2422SuffixProof2_0_1_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good2_0_1 : turboEval 5 st2_0_1 = false := by
  rw [← turboFrontier_correct 5 1,c2_0_1]
  simp only [List.any_cons,List.any_nil,good2_0_1_0,good2_0_1_1,good2_0_1_2,good2_0_1_3,Bool.false_or]
#print axioms good2_0_1
end ShanDenseSemantics.FanoMinus.M2422
