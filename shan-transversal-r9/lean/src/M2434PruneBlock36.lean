import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr36 : List (List Mask) := [[641, 1154, 2240, 3088], [641, 770, 1154, 2240], [641, 772, 1154, 2240], [641, 776, 1154, 2240], [641, 784, 1154, 2240], [641, 832, 1154, 2240], [641, 1160, 2192, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered36 : (pr36.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r72] := by decide +kernel
#print axioms filtered36
end ShanDenseSemantics.FanoMinus.M2434Census
