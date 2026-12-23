import M2435Pin4_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no4_5_5 : turboEval 5 q4_5_5 = false := by decide +kernel
#print axioms no4_5_5
end ShanDenseSemantics.FanoMinus.M2435N
