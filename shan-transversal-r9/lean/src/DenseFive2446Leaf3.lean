import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q3Empty : turboFrontier 5 6 q3 = [] := by decide +kernel
theorem q3False : turboEval 5 q3 = false := by rw [← turboFrontier_correct 5 6,q3Empty]; rfl
#print axioms q3False
end ShanDenseSemantics.FanoMinus
