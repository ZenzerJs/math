import M2435Leaf1_0
import M2435Leaf1_1
import M2435Leaf1_2
import M2435Leaf1_3
import M2435Leaf1_4
import M2435Leaf1_5
import M2435Leaf1_6
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem rowPart1 : (fiveFront 24 3 5 1 1).any (turboEval 5) = false := by
  rw [pinPart1]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no1_0,no1_1,no1_2,no1_3,no1_4,no1_5,no1_6]
#print axioms rowPart1
end ShanDenseSemantics.FanoMinus.M2435N
