import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr37 : List (List Mask) := [[641, 1160, 2192, 3074], [641, 1160, 2192, 3104], [641, 1160, 2192, 3136], [641, 770, 1160, 2192], [641, 776, 1160, 2192], [641, 784, 1160, 2192], [641, 800, 1160, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered37 : (pr37.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r73,r74,r75,r76,r77,r78] := by decide +kernel
#print axioms filtered37
end ShanDenseSemantics.FanoMinus.M2434Census
