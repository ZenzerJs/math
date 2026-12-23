import M2435Pin5_3
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no5_3_5 : turboEval 5 q5_3_5 = false := by decide +kernel
#print axioms no5_3_5
end ShanDenseSemantics.FanoMinus.M2435N
