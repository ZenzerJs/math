import DenseFive2446Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem q6Empty : turboFrontier 5 6 q6 = [] := by decide +kernel
theorem q6False : turboEval 5 q6 = false := by rw [← turboFrontier_correct 5 6,q6Empty]; rfl
#print axioms q6False
end ShanDenseSemantics.FanoMinus
