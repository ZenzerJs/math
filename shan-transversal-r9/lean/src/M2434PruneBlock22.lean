import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr22 : List (List Mask) := [[641, 776, 2178, 3136], [641, 784, 2178, 3073], [641, 784, 2178, 3076], [641, 784, 2178, 3080], [641, 784, 2178, 3088], [641, 784, 2178, 3104], [641, 784, 2178, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered22 : (pr22.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r37,r38] := by decide +kernel
#print axioms filtered22
end ShanDenseSemantics.FanoMinus.M2434Census
