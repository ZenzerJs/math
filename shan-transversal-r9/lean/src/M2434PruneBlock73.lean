import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr73 : List (List Mask) := [[385, 656, 1154, 2240], [385, 656, 1160, 2240], [385, 656, 1184, 2240], [385, 704, 1154, 2180], [385, 704, 1154, 2192], [385, 704, 1168, 2208], [386, 644, 1168, 2208]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered73 : (pr73.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r163] := by decide +kernel
#print axioms filtered73
end ShanDenseSemantics.FanoMinus.M2434Census
