import M2422SuffixPin1_0_3
import M2422SuffixProof1_0_3_0
import M2422SuffixProof1_0_3_1
import M2422SuffixProof1_0_3_2
import M2422SuffixProof1_0_3_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good1_0_3 : turboEval 5 st1_0_3 = false := by
  rw [← turboFrontier_correct 5 1,c1_0_3]
  simp only [List.any_cons,List.any_nil,good1_0_3_0,good1_0_3_1,good1_0_3_2,good1_0_3_3,Bool.false_or]
#print axioms good1_0_3
end ShanDenseSemantics.FanoMinus.M2422
