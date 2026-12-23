import M2422SuffixPin5
import M2422SuffixProof5_0
import M2422SuffixProof5_1
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem good5 : turboEval 5 (startEval lit5) = false := by
  rw [← turboFrontier_correct 5 1,c5]
  simp only [List.any_cons,List.any_nil,good5_0,good5_1,Bool.false_or]
#print axioms good5
end ShanDenseSemantics.FanoMinus.M2422
