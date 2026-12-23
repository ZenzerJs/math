import M2422SuffixPin3_1_1
import M2422SuffixProof3_1_1_0
import M2422SuffixProof3_1_1_1
import M2422SuffixProof3_1_1_2
import M2422SuffixProof3_1_1_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good3_1_1 : turboEval 5 st3_1_1 = false := by
  rw [← turboFrontier_correct 5 1,c3_1_1]
  simp only [List.any_cons,List.any_nil,good3_1_1_0,good3_1_1_1,good3_1_1_2,good3_1_1_3,Bool.false_or]
#print axioms good3_1_1
end ShanDenseSemantics.FanoMinus.M2422
