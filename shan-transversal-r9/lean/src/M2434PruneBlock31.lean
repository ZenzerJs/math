import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr31 : List (List Mask) := [[641, 832, 2240, 3073], [641, 832, 2240, 3074], [641, 832, 2240, 3080], [641, 832, 2240, 3088], [641, 1154, 2180, 3073], [641, 1154, 2180, 3080], [641, 1154, 2180, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered31 : (pr31.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r50,r51,r52] := by decide +kernel
#print axioms filtered31
end ShanDenseSemantics.FanoMinus.M2434Census
