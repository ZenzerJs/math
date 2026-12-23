import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good8 : turboEval 5 (startEval lit8) = false := by decide +kernel
#print axioms good8
end ShanDenseSemantics.FanoMinus.M2422
