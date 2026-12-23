import M2422Table
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
def b2 : List (List Mask) := [[2240, 3073], [769, 2240], [832, 2240], [1153, 2178], [1153, 2184], [1153, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p2 : (b2.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[1153, 2178], [1153, 2184]] := by decide +kernel
#print axioms p2
end ShanDenseSemantics.FanoMinus.M2422
