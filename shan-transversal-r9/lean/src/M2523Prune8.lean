import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b8 : List (List Mask) := [[641, 776, 2240], [641, 832, 2240], [641, 1154, 2180], [641, 1154, 2184], [641, 1154, 2240], [641, 1160, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p8 : (b8.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[641, 1154, 2180], [641, 1154, 2184], [641, 1160, 2192]] := by decide +kernel
#print axioms p8
end ShanDenseSemantics.FanoMinus.M2523
