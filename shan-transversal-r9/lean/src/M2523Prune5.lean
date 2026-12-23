import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b5 : List (List Mask) := [[1153, 2240, 3074], [1153, 2240, 3080], [769, 1153, 2240], [770, 1153, 2240], [776, 1153, 2240], [832, 1153, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p5 : (b5.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [] := by decide +kernel
#print axioms p5
end ShanDenseSemantics.FanoMinus.M2523
