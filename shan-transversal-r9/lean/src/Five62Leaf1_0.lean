import Five62Base1
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf1_0 : turboEval 5 t1_0 = false := by decide +kernel
#print axioms leaf1_0
end ShanDenseSemantics.FanoMinus.Five62
