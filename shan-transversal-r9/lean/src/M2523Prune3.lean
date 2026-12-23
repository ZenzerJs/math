import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b3 : List (List Mask) := [[1153, 2178, 3076], [1153, 2178, 3080], [1153, 2178, 3136], [769, 1153, 2178], [772, 1153, 2178], [776, 1153, 2178]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p3 : (b3.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[1153, 2178, 3076], [1153, 2178, 3080], [769, 1153, 2178], [772, 1153, 2178], [776, 1153, 2178]] := by decide +kernel
#print axioms p3
end ShanDenseSemantics.FanoMinus.M2523
