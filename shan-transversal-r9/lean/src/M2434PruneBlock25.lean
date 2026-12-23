import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr25 : List (List Mask) := [[641, 784, 2184, 3136], [641, 832, 2184, 3136], [641, 770, 2192, 3073], [641, 770, 2192, 3074], [641, 770, 2192, 3076], [641, 770, 2192, 3080], [641, 770, 2192, 3104]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered25 : (pr25.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r42,r43] := by decide +kernel
#print axioms filtered25
end ShanDenseSemantics.FanoMinus.M2434Census
