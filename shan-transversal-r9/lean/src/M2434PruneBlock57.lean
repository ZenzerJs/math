import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr57 : List (List Mask) := [[642, 784, 1156, 2184], [642, 832, 1156, 2184], [642, 1156, 2192, 3073], [642, 1156, 2192, 3074], [642, 1156, 2192, 3080], [642, 1156, 2192, 3104], [642, 1156, 2192, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered57 : (pr57.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r127,r128,r129,r130,r131] := by decide +kernel
#print axioms filtered57
end ShanDenseSemantics.FanoMinus.M2434Census
