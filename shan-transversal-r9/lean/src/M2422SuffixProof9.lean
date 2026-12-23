import M2422SuffixPin9
import M2422SuffixProof9_0
import M2422SuffixProof9_1
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good9 : turboEval 5 (startEval lit9) = false := by
  rw [← turboFrontier_correct 5 1,c9]
  simp only [List.any_cons,List.any_nil,good9_0,good9_1,Bool.false_or]
#print axioms good9
end ShanDenseSemantics.FanoMinus.M2422
