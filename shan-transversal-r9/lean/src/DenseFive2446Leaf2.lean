import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q2Empty : turboFrontier 5 6 q2 = [] := by decide +kernel
theorem q2False : turboEval 5 q2 = false := by rw [← turboFrontier_correct 5 6,q2Empty]; rfl
#print axioms q2False
end ShanDenseSemantics.FanoMinus
