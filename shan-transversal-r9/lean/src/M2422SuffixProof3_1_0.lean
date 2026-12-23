import M2422SuffixPin3_1_0
import M2422SuffixProof3_1_0_0
import M2422SuffixProof3_1_0_1
import M2422SuffixProof3_1_0_2
import M2422SuffixProof3_1_0_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good3_1_0 : turboEval 5 st3_1_0 = false := by
  rw [← turboFrontier_correct 5 1,c3_1_0]
  simp only [List.any_cons,List.any_nil,good3_1_0_0,good3_1_0_1,good3_1_0_2,good3_1_0_3,Bool.false_or]
#print axioms good3_1_0
end ShanDenseSemantics.FanoMinus.M2422
