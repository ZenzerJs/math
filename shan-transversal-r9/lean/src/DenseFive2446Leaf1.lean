import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q1Empty : turboFrontier 5 6 q1 = [] := by decide +kernel
theorem q1False : turboEval 5 q1 = false := by rw [← turboFrontier_correct 5 6,q1Empty]; rfl
#print axioms q1False
end ShanDenseSemantics.FanoMinus
