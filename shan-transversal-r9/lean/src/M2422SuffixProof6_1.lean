import M2422SuffixPin6
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good6_1 : turboEval 5 st6_1 = false := by decide +kernel
#print axioms good6_1
end ShanDenseSemantics.FanoMinus.M2422
