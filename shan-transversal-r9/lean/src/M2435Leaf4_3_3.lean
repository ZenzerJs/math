import M2435Pin4_3
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no4_3_3 : turboEval 5 q4_3_3 = false := by decide +kernel
#print axioms no4_3_3
end ShanDenseSemantics.FanoMinus.M2435N
