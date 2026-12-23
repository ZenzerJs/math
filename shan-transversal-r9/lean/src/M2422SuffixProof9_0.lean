import M2422SuffixPin9_0
import M2422SuffixProof9_0_0
import M2422SuffixProof9_0_1
import M2422SuffixProof9_0_2
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good9_0 : turboEval 5 st9_0 = false := by
  rw [← turboFrontier_correct 5 1,c9_0]
  simp only [List.any_cons,List.any_nil,good9_0_0,good9_0_1,good9_0_2,Bool.false_or]
#print axioms good9_0
end ShanDenseSemantics.FanoMinus.M2422
