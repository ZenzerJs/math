import M2422SuffixPin1_0_2
import M2422SuffixProof1_0_2_0
import M2422SuffixProof1_0_2_1
import M2422SuffixProof1_0_2_2
import M2422SuffixProof1_0_2_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good1_0_2 : turboEval 5 st1_0_2 = false := by
  rw [← turboFrontier_correct 5 1,c1_0_2]
  simp only [List.any_cons,List.any_nil,good1_0_2_0,good1_0_2_1,good1_0_2_2,good1_0_2_3,Bool.false_or]
#print axioms good1_0_2
end ShanDenseSemantics.FanoMinus.M2422
