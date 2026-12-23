import M2422SuffixPin5
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good5_1 : turboEval 5 st5_1 = false := by decide +kernel
#print axioms good5_1
end ShanDenseSemantics.FanoMinus.M2422
