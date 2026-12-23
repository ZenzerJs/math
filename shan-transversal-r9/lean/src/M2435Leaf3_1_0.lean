import M2435Pin3_1
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no3_1_0 : turboEval 5 q3_1_0 = false := by decide +kernel
#print axioms no3_1_0
end ShanDenseSemantics.FanoMinus.M2435N
