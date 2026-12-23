import M2422SuffixPin1_0_1
import M2422SuffixProof1_0_1_0
import M2422SuffixProof1_0_1_1
import M2422SuffixProof1_0_1_2
import M2422SuffixProof1_0_1_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good1_0_1 : turboEval 5 st1_0_1 = false := by
  rw [← turboFrontier_correct 5 1,c1_0_1]
  simp only [List.any_cons,List.any_nil,good1_0_1_0,good1_0_1_1,good1_0_1_2,good1_0_1_3,Bool.false_or]
#print axioms good1_0_1
end ShanDenseSemantics.FanoMinus.M2422
