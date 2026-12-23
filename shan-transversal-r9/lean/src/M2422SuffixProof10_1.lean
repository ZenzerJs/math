import M2422SuffixPin10_1
import M2422SuffixProof10_1_0
import M2422SuffixProof10_1_1
import M2422SuffixProof10_1_2
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good10_1 : turboEval 5 st10_1 = false := by
  rw [← turboFrontier_correct 5 1,c10_1]
  simp only [List.any_cons,List.any_nil,good10_1_0,good10_1_1,good10_1_2,Bool.false_or]
#print axioms good10_1
end ShanDenseSemantics.FanoMinus.M2422
