import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr24 : List (List Mask) := [[641, 770, 2184, 3076], [641, 770, 2184, 3088], [641, 770, 2184, 3136], [641, 776, 2184, 3073], [641, 776, 2184, 3074], [641, 776, 2184, 3136], [641, 784, 2184, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered24 : (pr24.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r40,r41] := by decide +kernel
#print axioms filtered24
end ShanDenseSemantics.FanoMinus.M2434Census
