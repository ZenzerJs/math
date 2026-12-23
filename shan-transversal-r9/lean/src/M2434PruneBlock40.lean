import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr40 : List (List Mask) := [[641, 784, 1168, 2208], [641, 832, 1168, 2208], [641, 1168, 2240, 3073], [641, 1168, 2240, 3074], [641, 1168, 2240, 3080], [641, 1168, 2240, 3104], [641, 770, 1168, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered40 : (pr40.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r84] := by decide +kernel
#print axioms filtered40
end ShanDenseSemantics.FanoMinus.M2434Census
