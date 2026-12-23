import DenseFive2535Base1
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_1_5 : turboEval 5 r1_5 = false := by decide +kernel
#print axioms row2535_1_5
end ShanDenseSemantics.FanoMinus
