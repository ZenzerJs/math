import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q4Empty : turboFrontier 5 6 q4 = [] := by decide +kernel
theorem q4False : turboEval 5 q4 = false := by rw [← turboFrontier_correct 5 6,q4Empty]; rfl
#print axioms q4False
end ShanDenseSemantics.FanoMinus
