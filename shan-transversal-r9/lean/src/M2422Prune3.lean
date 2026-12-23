import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
def b3 : List (List Mask) := [[641, 2178], [641, 2184], [641, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p3 : (b3.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[641, 2178], [641, 2184]] := by decide +kernel
#print axioms p3
end ShanDenseSemantics.FanoMinus.M2422
