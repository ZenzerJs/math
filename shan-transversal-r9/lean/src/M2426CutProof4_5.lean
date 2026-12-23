import M2426CutPin4
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good4_5 : turboEval 5 st4_5 = false := by decide +kernel
#print axioms good4_5
end ShanDenseSemantics.FanoMinus.M2426Next
