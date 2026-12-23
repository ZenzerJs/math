import M2435Pin5_1
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no5_1_3 : turboEval 5 q5_1_3 = false := by decide +kernel
#print axioms no5_1_3
end ShanDenseSemantics.FanoMinus.M2435N
