import M2435Pin1_1
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no1_1_2 : turboEval 5 q1_1_2 = false := by decide +kernel
#print axioms no1_1_2
end ShanDenseSemantics.FanoMinus.M2435N
