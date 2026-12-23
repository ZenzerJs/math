import M2435Pin2_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no2_5_3 : turboEval 5 q2_5_3 = false := by decide +kernel
#print axioms no2_5_3
end ShanDenseSemantics.FanoMinus.M2435N
