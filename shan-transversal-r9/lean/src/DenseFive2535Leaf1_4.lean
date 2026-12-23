import DenseFive2535Base1
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_1_4 : turboEval 5 r1_4 = false := by decide +kernel
#print axioms row2535_1_4
end ShanDenseSemantics.FanoMinus
