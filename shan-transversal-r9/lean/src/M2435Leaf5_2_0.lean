import M2435Pin5_2
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no5_2_0 : turboEval 5 q5_2_0 = false := by decide +kernel
#print axioms no5_2_0
end ShanDenseSemantics.FanoMinus.M2435N
