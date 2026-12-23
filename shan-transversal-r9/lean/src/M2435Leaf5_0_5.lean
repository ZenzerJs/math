import M2435Pin5_0
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no5_0_5 : turboEval 5 q5_0_5 = false := by decide +kernel
#print axioms no5_0_5
end ShanDenseSemantics.FanoMinus.M2435N
