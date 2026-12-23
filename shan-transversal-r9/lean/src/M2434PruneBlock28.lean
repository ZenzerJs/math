import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr28 : List (List Mask) := [[641, 800, 2192, 3104], [641, 800, 2192, 3136], [641, 832, 2192, 3073], [641, 832, 2192, 3074], [641, 832, 2192, 3080], [641, 832, 2192, 3104], [641, 832, 2192, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered28 : (pr28.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r49] := by decide +kernel
#print axioms filtered28
end ShanDenseSemantics.FanoMinus.M2434Census
