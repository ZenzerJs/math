import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr23 : List (List Mask) := [[641, 832, 2178, 3073], [641, 832, 2178, 3076], [641, 832, 2178, 3080], [641, 832, 2178, 3088], [641, 832, 2178, 3136], [641, 770, 2184, 3073], [641, 770, 2184, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered23 : (pr23.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r39] := by decide +kernel
#print axioms filtered23
end ShanDenseSemantics.FanoMinus.M2434Census
