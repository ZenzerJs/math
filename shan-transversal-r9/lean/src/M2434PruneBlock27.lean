import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr27 : List (List Mask) := [[641, 784, 2192, 3074], [641, 784, 2192, 3080], [641, 784, 2192, 3104], [641, 784, 2192, 3136], [641, 800, 2192, 3073], [641, 800, 2192, 3074], [641, 800, 2192, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered27 : (pr27.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r48] := by decide +kernel
#print axioms filtered27
end ShanDenseSemantics.FanoMinus.M2434Census
