import DenseFive2535Base5
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_5_4 : turboEval 5 r5_4 = false := by decide +kernel
#print axioms row2535_5_4
end ShanDenseSemantics.FanoMinus
