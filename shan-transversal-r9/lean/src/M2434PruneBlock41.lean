import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr41 : List (List Mask) := [[641, 776, 1168, 2240], [641, 784, 1168, 2240], [641, 800, 1168, 2240], [641, 832, 1168, 2240], [642, 769, 2180, 3073], [642, 769, 2180, 3074], [642, 769, 2180, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered41 : (pr41.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r85,r86] := by decide +kernel
#print axioms filtered41
end ShanDenseSemantics.FanoMinus.M2434Census
