import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr21 : List (List Mask) := [[641, 772, 2178, 3080], [641, 772, 2178, 3088], [641, 772, 2178, 3136], [641, 776, 2178, 3073], [641, 776, 2178, 3076], [641, 776, 2178, 3080], [641, 776, 2178, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered21 : (pr21.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r33,r34,r35,r36] := by decide +kernel
#print axioms filtered21
end ShanDenseSemantics.FanoMinus.M2434Census
