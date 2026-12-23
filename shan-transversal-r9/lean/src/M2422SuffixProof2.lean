import M2422SuffixPin2
import M2422SuffixProof2_0
import M2422SuffixProof2_1
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good2 : turboEval 5 (startEval lit2) = false := by
  rw [← turboFrontier_correct 5 1,c2]
  simp only [List.any_cons,List.any_nil,good2_0,good2_1,Bool.false_or]
#print axioms good2
end ShanDenseSemantics.FanoMinus.M2422
