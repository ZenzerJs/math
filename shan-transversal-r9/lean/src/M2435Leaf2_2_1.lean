import M2435Pin2_2
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no2_2_1 : turboEval 5 q2_2_1 = false := by decide +kernel
#print axioms no2_2_1
end ShanDenseSemantics.FanoMinus.M2435N
