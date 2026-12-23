import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p3Empty : turboFrontier 5 6 p3 = [] := by decide +kernel
theorem p3False : turboEval 5 p3 = false := by rw [← turboFrontier_correct 5 6,p3Empty]; rfl
#print axioms p3False
end ShanDenseSemantics.FanoMinus
