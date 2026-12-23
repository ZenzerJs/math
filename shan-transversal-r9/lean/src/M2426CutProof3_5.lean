import M2426CutPin3
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good3_5 : turboEval 5 st3_5 = false := by decide +kernel
#print axioms good3_5
end ShanDenseSemantics.FanoMinus.M2426Next
