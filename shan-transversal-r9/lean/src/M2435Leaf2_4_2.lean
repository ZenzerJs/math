import M2435Pin2_4
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no2_4_2 : turboEval 5 q2_4_2 = false := by decide +kernel
#print axioms no2_4_2
end ShanDenseSemantics.FanoMinus.M2435N
