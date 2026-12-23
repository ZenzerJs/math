import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b1 : List (List Mask) := [[770, 2177, 3136], [776, 2177, 3074], [776, 2177, 3080], [776, 2177, 3088], [776, 2177, 3136], [832, 2177, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p1 : (b1.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[776, 2177, 3074], [776, 2177, 3080]] := by decide +kernel
#print axioms p1
end ShanDenseSemantics.FanoMinus.M2523
