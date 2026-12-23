import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr39 : List (List Mask) := [[641, 832, 1160, 2240], [641, 1168, 2208, 3073], [641, 1168, 2208, 3074], [641, 1168, 2208, 3080], [641, 1168, 2208, 3136], [641, 770, 1168, 2208], [641, 776, 1168, 2208]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered39 : (pr39.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r79,r80,r81,r82,r83] := by decide +kernel
#print axioms filtered39
end ShanDenseSemantics.FanoMinus.M2434Census
