import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr33 : List (List Mask) := [[641, 1154, 2184, 3088], [641, 1154, 2184, 3136], [641, 770, 1154, 2184], [641, 772, 1154, 2184], [641, 776, 1154, 2184], [641, 784, 1154, 2184], [641, 832, 1154, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered33 : (pr33.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r58,r59,r60,r61,r62] := by decide +kernel
#print axioms filtered33
end ShanDenseSemantics.FanoMinus.M2434Census
