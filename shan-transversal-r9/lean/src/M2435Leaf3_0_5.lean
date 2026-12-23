import M2435Pin3_0
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no3_0_5 : turboEval 5 q3_0_5 = false := by decide +kernel
#print axioms no3_0_5
end ShanDenseSemantics.FanoMinus.M2435N
