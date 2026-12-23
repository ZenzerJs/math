import M2422SuffixPin5_0_0
import M2422SuffixProof5_0_0_0
import M2422SuffixProof5_0_0_1
import M2422SuffixProof5_0_0_2
import M2422SuffixProof5_0_0_3
import M2422SuffixProof5_0_0_4
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good5_0_0 : turboEval 5 st5_0_0 = false := by
  rw [← turboFrontier_correct 5 1,c5_0_0]
  simp only [List.any_cons,List.any_nil,good5_0_0_0,good5_0_0_1,good5_0_0_2,good5_0_0_3,good5_0_0_4,Bool.false_or]
#print axioms good5_0_0
end ShanDenseSemantics.FanoMinus.M2422
