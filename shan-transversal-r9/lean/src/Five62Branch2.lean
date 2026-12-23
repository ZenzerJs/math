import Five62Base2
import Five62Leaf2_0
import Five62Leaf2_1
import Five62Leaf2_2
import Five62Leaf2_3
import Five62Leaf2_4
import Five62Leaf2_5
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
theorem branch2 : turboEval 5 s2 = false := by
  rw [← turboFrontier_correct 5 1,pin2]
  simp only [List.any_cons,List.any_nil,leaf2_0,leaf2_1,leaf2_2,leaf2_3,leaf2_4,leaf2_5,Bool.false_or]
#print axioms branch2
end ShanDenseSemantics.FanoMinus.Five62
