import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b6 : List (List Mask) := [[641, 2178, 3073], [641, 2178, 3076], [641, 2178, 3080], [641, 2178, 3136], [641, 2184, 3073], [641, 2184, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p6 : (b6.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[641, 2178, 3073], [641, 2178, 3076], [641, 2178, 3080], [641, 2184, 3073], [641, 2184, 3074]] := by decide +kernel
#print axioms p6
end ShanDenseSemantics.FanoMinus.M2523
