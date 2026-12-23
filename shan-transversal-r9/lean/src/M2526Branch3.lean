import M2526Base3
import M2526Leaf3_0
import M2526Leaf3_1
import M2526Leaf3_2
import M2526Leaf3_3
import M2526Leaf3_4
import M2526Leaf3_5
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem branch3 : turboEval 5 s3 = false := by
  rw [← turboFrontier_correct 5 1,pin3]
  simp only [List.any_cons,List.any_nil,leaf3_0,leaf3_1,leaf3_2,leaf3_3,leaf3_4,leaf3_5,Bool.false_or]
#print axioms branch3
end ShanDenseSemantics.FanoMinus.M2526Next
