import M2422SuffixPin10
import M2422SuffixProof10_0
import M2422SuffixProof10_1
import M2422SuffixProof10_2
import M2422SuffixProof10_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good10 : turboEval 5 (startEval lit10) = false := by
  rw [← turboFrontier_correct 5 1,c10]
  simp only [List.any_cons,List.any_nil,good10_0,good10_1,good10_2,good10_3,Bool.false_or]
#print axioms good10
end ShanDenseSemantics.FanoMinus.M2422
