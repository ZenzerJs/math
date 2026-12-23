import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr2 : List (List Mask) := [[776, 1153, 2178, 3088], [776, 1153, 2178, 3136], [784, 1153, 2178, 3076], [784, 1153, 2178, 3080], [784, 1153, 2178, 3088], [784, 1153, 2178, 3104], [784, 1153, 2178, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered2 : (pr2.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r7] := by decide +kernel
#print axioms filtered2
end ShanDenseSemantics.FanoMinus.M2434Census
