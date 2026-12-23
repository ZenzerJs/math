import M2435Leaf3_0
import M2435Leaf3_1
import M2435Leaf3_2
import M2435Leaf3_3
import M2435Leaf3_4
import M2435Leaf3_5
import M2435Leaf3_6
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem rowPart3 : (fiveFront 24 3 5 3 1).any (turboEval 5) = false := by
  rw [pinPart3]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no3_0,no3_1,no3_2,no3_3,no3_4,no3_5,no3_6]
#print axioms rowPart3
end ShanDenseSemantics.FanoMinus.M2435N
