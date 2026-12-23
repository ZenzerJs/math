import M2435Leaf2_0
import M2435Leaf2_1
import M2435Leaf2_2
import M2435Leaf2_3
import M2435Leaf2_4
import M2435Leaf2_5
import M2435Leaf2_6
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem rowPart2 : (fiveFront 24 3 5 2 1).any (turboEval 5) = false := by
  rw [pinPart2]
  simp only [List.any_cons,List.any_nil,Bool.false_or,no2_0,no2_1,no2_2,no2_3,no2_4,no2_5,no2_6]
#print axioms rowPart2
end ShanDenseSemantics.FanoMinus.M2435N
