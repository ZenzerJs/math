import M2422SuffixPin3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good3_3 : turboEval 5 st3_3 = false := by decide +kernel
#print axioms good3_3
end ShanDenseSemantics.FanoMinus.M2422
