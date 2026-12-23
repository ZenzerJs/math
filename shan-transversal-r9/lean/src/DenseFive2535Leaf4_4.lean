import DenseFive2535Base4
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_4_4 : turboEval 5 r4_4 = false := by decide +kernel
#print axioms row2535_4_4
end ShanDenseSemantics.FanoMinus
