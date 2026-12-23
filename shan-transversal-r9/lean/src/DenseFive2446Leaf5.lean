import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q5Empty : turboFrontier 5 6 q5 = [] := by decide +kernel
theorem q5False : turboEval 5 q5 = false := by rw [← turboFrontier_correct 5 6,q5Empty]; rfl
#print axioms q5False
end ShanDenseSemantics.FanoMinus
