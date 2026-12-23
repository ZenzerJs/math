import M2422SuffixPin6
import M2422SuffixProof6_0
import M2422SuffixProof6_1
import M2422SuffixProof6_2
import M2422SuffixProof6_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good6 : turboEval 5 (startEval lit6) = false := by
  rw [← turboFrontier_correct 5 1,c6]
  simp only [List.any_cons,List.any_nil,good6_0,good6_1,good6_2,good6_3,Bool.false_or]
#print axioms good6
end ShanDenseSemantics.FanoMinus.M2422
