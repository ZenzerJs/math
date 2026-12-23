import M2422SuffixPin10
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good10_2 : turboEval 5 st10_2 = false := by decide +kernel
#print axioms good10_2
end ShanDenseSemantics.FanoMinus.M2422
