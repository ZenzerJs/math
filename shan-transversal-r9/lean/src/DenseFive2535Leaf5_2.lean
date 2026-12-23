import DenseFive2535Base5
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_5_2 : turboEval 5 r5_2 = false := by decide +kernel
#print axioms row2535_5_2
end ShanDenseSemantics.FanoMinus
