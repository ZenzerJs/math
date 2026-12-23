import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
def b0 : List (List Mask) := [[769, 3073], [769, 3074], [769, 3080], [769, 3136], [832, 3136], [2177, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p0 : (b0.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[769, 3073], [769, 3080], [2177, 3074]] := by decide +kernel
#print axioms p0
end ShanDenseSemantics.FanoMinus.M2422
