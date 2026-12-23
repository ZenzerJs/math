import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p4Empty : turboFrontier 5 6 p4 = [] := by decide +kernel
theorem p4False : turboEval 5 p4 = false := by rw [← turboFrontier_correct 5 6,p4Empty]; rfl
#print axioms p4False
end ShanDenseSemantics.FanoMinus
