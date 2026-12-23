import M2426CutPin5
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good5_5 : turboEval 5 st5_5 = false := by decide +kernel
#print axioms good5_5
end ShanDenseSemantics.FanoMinus.M2426Next
