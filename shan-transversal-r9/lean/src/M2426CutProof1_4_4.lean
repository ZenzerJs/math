import M2426CutPin1_4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good1_4_4 : turboEval 5 st1_4_4 = false := by decide +kernel
#print axioms good1_4_4
end ShanDenseSemantics.FanoMinus.M2426Next
