import M2422SuffixPin1_2_0
import M2422SuffixProof1_2_0_0
import M2422SuffixProof1_2_0_1
import M2422SuffixProof1_2_0_2
import M2422SuffixProof1_2_0_3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good1_2_0 : turboEval 5 st1_2_0 = false := by
  rw [← turboFrontier_correct 5 1,c1_2_0]
  simp only [List.any_cons,List.any_nil,good1_2_0_0,good1_2_0_1,good1_2_0_2,good1_2_0_3,Bool.false_or]
#print axioms good1_2_0
end ShanDenseSemantics.FanoMinus.M2422
