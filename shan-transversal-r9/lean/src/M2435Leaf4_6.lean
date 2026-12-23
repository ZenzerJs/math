import M2435Base4
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no4_6 : turboEval 5 q4_6 = false := by decide +kernel
#print axioms no4_6
end ShanDenseSemantics.FanoMinus.M2435N
