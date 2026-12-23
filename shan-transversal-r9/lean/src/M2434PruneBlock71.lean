import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr71 : List (List Mask) := [[704, 772, 1154, 2192], [385, 642, 1156, 2184], [385, 642, 1156, 2192], [385, 642, 1156, 2240], [385, 642, 1160, 2192], [385, 642, 1160, 2240], [385, 642, 1168, 2208]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered71 : (pr71.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r154,r155,r156,r157] := by decide +kernel
#print axioms filtered71
end ShanDenseSemantics.FanoMinus.M2434Census
