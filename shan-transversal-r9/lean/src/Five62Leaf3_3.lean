import Five62Base3
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf3_3 : turboEval 5 t3_3 = false := by decide +kernel
#print axioms leaf3_3
end ShanDenseSemantics.FanoMinus.Five62
