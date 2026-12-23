import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p2Empty : turboFrontier 5 6 p2 = [] := by decide +kernel
theorem p2False : turboEval 5 p2 = false := by rw [← turboFrontier_correct 5 6,p2Empty]; rfl
#print axioms p2False
end ShanDenseSemantics.FanoMinus
