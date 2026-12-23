import M2526Base1
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf1_5 : turboEval 5 t1_5 = false := by decide +kernel
#print axioms leaf1_5
end ShanDenseSemantics.FanoMinus.M2526Next
