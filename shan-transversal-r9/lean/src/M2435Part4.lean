import M2435Leaf4_0
import M2435Leaf4_1
import M2435Leaf4_2
import M2435Leaf4_3
import M2435Leaf4_4
import M2435Leaf4_5
import M2435Leaf4_6
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem rowPart4 : (fiveFront 24 3 5 4 1).any (turboEval 5) = false := by
  rw [pinPart4]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no4_0,no4_1,no4_2,no4_3,no4_4,no4_5,no4_6]
#print axioms rowPart4
end ShanDenseSemantics.FanoMinus.M2435N
