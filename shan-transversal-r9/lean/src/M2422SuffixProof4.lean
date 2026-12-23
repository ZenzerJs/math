import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good4 : turboEval 5 (startEval lit4) = false := by decide +kernel
#print axioms good4
end ShanDenseSemantics.FanoMinus.M2422
