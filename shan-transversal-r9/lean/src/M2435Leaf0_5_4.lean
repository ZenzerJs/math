import M2435Pin0_5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem no0_5_4 : turboEval 5 q0_5_4 = false := by decide +kernel
#print axioms no0_5_4
end ShanDenseSemantics.FanoMinus.M2435N
