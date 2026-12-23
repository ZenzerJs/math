import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good0 : turboEval 5 (startEval lit0) = false := by decide +kernel
#print axioms good0
end ShanDenseSemantics.FanoMinus.M2422
