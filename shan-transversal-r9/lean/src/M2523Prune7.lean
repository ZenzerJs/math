import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b7 : List (List Mask) := [[641, 2184, 3088], [641, 2184, 3136], [641, 2240, 3073], [641, 2240, 3074], [641, 2240, 3080], [641, 770, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p7 : (b7.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[641, 2184, 3088]] := by decide +kernel
#print axioms p7
end ShanDenseSemantics.FanoMinus.M2523
