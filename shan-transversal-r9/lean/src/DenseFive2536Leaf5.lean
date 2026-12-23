import DenseFive2536Base
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem p5Empty : turboFrontier 5 6 p5 = [] := by decide +kernel
theorem p5False : turboEval 5 p5 = false := by rw [← turboFrontier_correct 5 6,p5Empty]; rfl
#print axioms p5False
end ShanDenseSemantics.FanoMinus
