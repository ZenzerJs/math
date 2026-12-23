import M2435Pin4_4
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no4_4_0 : turboEval 5 q4_4_0 = false := by decide +kernel
#print axioms no4_4_0
end ShanDenseSemantics.FanoMinus.M2435N
