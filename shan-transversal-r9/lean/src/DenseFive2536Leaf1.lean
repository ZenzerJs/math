import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p1Empty : turboFrontier 5 6 p1 = [] := by decide +kernel
theorem p1False : turboEval 5 p1 = false := by rw [← turboFrontier_correct 5 6,p1Empty]; rfl
#print axioms p1False
end ShanDenseSemantics.FanoMinus
