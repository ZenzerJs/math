import M2426CutPin1_3
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good1_3_1 : turboEval 5 st1_3_1 = false := by decide +kernel
#print axioms good1_3_1
end ShanDenseSemantics.FanoMinus.M2426Next
