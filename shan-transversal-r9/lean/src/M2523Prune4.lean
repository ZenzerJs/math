import M2523Table
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
def b4 : List (List Mask) := [[832, 1153, 2178], [1153, 2184, 3074], [1153, 2184, 3136], [769, 1153, 2184], [770, 1153, 2184], [832, 1153, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem p4 : (b4.filter (fun B => !hasFourB (seed 5 2 ++ B))) = [[1153, 2184, 3074], [769, 1153, 2184], [770, 1153, 2184]] := by decide +kernel
#print axioms p4
end ShanDenseSemantics.FanoMinus.M2523
