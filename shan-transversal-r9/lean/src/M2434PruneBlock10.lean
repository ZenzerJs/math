import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr10 : List (List Mask) := [[784, 1153, 2240, 3080], [784, 1153, 2240, 3088], [784, 1153, 2240, 3104], [832, 1153, 2240, 3074], [832, 1153, 2240, 3080], [832, 1153, 2240, 3088], [769, 1154, 2180, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered10 : (pr10.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r17] := by decide +kernel
#print axioms filtered10
end ShanDenseSemantics.FanoMinus.M2434Census
