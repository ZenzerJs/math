import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr7 : List (List Mask) := [[784, 1153, 2192, 3104], [784, 1153, 2192, 3136], [800, 1153, 2192, 3074], [800, 1153, 2192, 3080], [800, 1153, 2192, 3104], [800, 1153, 2192, 3136], [832, 1153, 2192, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered7 : (pr7.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r16] := by decide +kernel
#print axioms filtered7
end ShanDenseSemantics.FanoMinus.M2434Census
