import M2435Pin1_3
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no1_3_5 : turboEval 5 q1_3_5 = false := by decide +kernel
#print axioms no1_3_5
end ShanDenseSemantics.FanoMinus.M2435N
