import M2524SuffixTable
namespace ShanDenseSemantics.FanoMinus.M2524
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good33 : turboEval 5 (startEval r33) = false := by decide +kernel
#print axioms good33
end ShanDenseSemantics.FanoMinus.M2524
