import DenseFive2535Base2
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_2_6 : turboEval 5 r2_6 = false := by decide +kernel
#print axioms row2535_2_6
end ShanDenseSemantics.FanoMinus
