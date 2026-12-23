import M2435Pin2_3
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no2_3_0 : turboEval 5 q2_3_0 = false := by decide +kernel
#print axioms no2_3_0
end ShanDenseSemantics.FanoMinus.M2435N
