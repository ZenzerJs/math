import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem good7 : turboEval 5 (startEval lit7) = false := by decide +kernel
#print axioms good7
end ShanDenseSemantics.FanoMinus.M2422
