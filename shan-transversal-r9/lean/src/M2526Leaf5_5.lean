import M2526Base5
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf5_5 : turboEval 5 t5_5 = false := by decide +kernel
#print axioms leaf5_5
end ShanDenseSemantics.FanoMinus.M2526Next
