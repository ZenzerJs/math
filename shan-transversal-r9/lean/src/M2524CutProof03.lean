import M2524SuffixTable
namespace ShanDenseSemantics.FanoMinus.M2524
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good03 : turboEval 5 (startEval r03) = false := by decide +kernel
#print axioms good03
end ShanDenseSemantics.FanoMinus.M2524
