import M2422SuffixPin6_0
import M2422SuffixProof6_0_0
import M2422SuffixProof6_0_1
import M2422SuffixProof6_0_2
import M2422SuffixProof6_0_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good6_0 : turboEval 5 st6_0 = false := by
  rw [← turboFrontier_correct 5 1,c6_0]
  simp only [List.any_cons,List.any_nil,good6_0_0,good6_0_1,good6_0_2,good6_0_3,Bool.false_or]
#print axioms good6_0
end ShanDenseSemantics.FanoMinus.M2422
