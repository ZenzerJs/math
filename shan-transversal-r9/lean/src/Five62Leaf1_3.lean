import Five62Base1
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf1_3 : turboEval 5 t1_3 = false := by decide +kernel
#print axioms leaf1_3
end ShanDenseSemantics.FanoMinus.Five62
