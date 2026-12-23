import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p6Empty : turboFrontier 5 6 p6 = [] := by decide +kernel
theorem p6False : turboEval 5 p6 = false := by rw [← turboFrontier_correct 5 6,p6Empty]; rfl
#print axioms p6False
end ShanDenseSemantics.FanoMinus
