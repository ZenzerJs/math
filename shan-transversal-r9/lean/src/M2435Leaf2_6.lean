import M2435Base2
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no2_6 : turboEval 5 q2_6 = false := by decide +kernel
#print axioms no2_6
end ShanDenseSemantics.FanoMinus.M2435N
