import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr20 : List (List Mask) := [[641, 770, 2178, 3073], [641, 770, 2178, 3076], [641, 770, 2178, 3080], [641, 770, 2178, 3088], [641, 770, 2178, 3136], [641, 772, 2178, 3073], [641, 772, 2178, 3076]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered20 : (pr20.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r31,r32] := by decide +kernel
#print axioms filtered20
end ShanDenseSemantics.FanoMinus.M2434Census
