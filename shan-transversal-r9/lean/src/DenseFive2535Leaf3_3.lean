import DenseFive2535Base3
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem row2535_3_3 : turboEval 5 r3_3 = false := by decide +kernel
#print axioms row2535_3_3
end ShanDenseSemantics.FanoMinus
