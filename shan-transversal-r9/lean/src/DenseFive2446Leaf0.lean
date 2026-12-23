import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q0Empty : turboFrontier 5 6 q0 = [] := by decide +kernel
theorem q0False : turboEval 5 q0 = false := by rw [← turboFrontier_correct 5 6,q0Empty]; rfl
#print axioms q0False
end ShanDenseSemantics.FanoMinus
