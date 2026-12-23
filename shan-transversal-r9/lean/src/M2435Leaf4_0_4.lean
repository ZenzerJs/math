import M2435Pin4_0
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no4_0_4 : turboEval 5 q4_0_4 = false := by decide +kernel
#print axioms no4_0_4
end ShanDenseSemantics.FanoMinus.M2435N
