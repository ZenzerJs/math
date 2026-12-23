import M2524SuffixTable
namespace ShanDenseSemantics.FanoMinus.M2524
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem good07 : turboEval 5 (startEval r07) = false := by decide +kernel
#print axioms good07
end ShanDenseSemantics.FanoMinus.M2524
