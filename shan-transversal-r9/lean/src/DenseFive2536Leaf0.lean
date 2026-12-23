import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p0Empty : turboFrontier 5 6 p0 = [] := by decide +kernel
theorem p0False : turboEval 5 p0 = false := by rw [← turboFrontier_correct 5 6,p0Empty]; rfl
#print axioms p0False
end ShanDenseSemantics.FanoMinus
