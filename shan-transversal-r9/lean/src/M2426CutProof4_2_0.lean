import M2426CutPin4_2
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good4_2_0 : turboEval 5 st4_2_0 = false := by decide +kernel
#print axioms good4_2_0
end ShanDenseSemantics.FanoMinus.M2426Next
