import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b9 : List (List Mask) := [[641, 1160, 2240], [704, 1153, 2178], [704, 1153, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p9 : (b9.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [] := by decide +kernel
#print axioms p9
end ShanDenseSemantics.FanoMinus.M2523
