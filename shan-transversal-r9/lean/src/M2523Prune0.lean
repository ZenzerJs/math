import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b0 : List (List Mask) := [[769, 2177, 3074], [769, 2177, 3080], [769, 2177, 3136], [770, 2177, 3074], [770, 2177, 3076], [770, 2177, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p0 : (b0.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[769, 2177, 3080], [770, 2177, 3074], [770, 2177, 3080]] := by decide +kernel
#print axioms p0
end ShanDenseSemantics.FanoMinus.M2523
