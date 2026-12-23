import M2526Base6
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem branch6 : turboEval 5 s6 = false := by
  rw [← turboFrontier_correct 5 1,pin6]
  rfl
#print axioms branch6
end ShanDenseSemantics.FanoMinus.M2526Next
