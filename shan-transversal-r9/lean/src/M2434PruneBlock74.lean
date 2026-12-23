import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr74 : List (List Mask) := [[386, 644, 1168, 2240], [386, 656, 1156, 2208], [386, 656, 1156, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered74 : (pr74.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r164] := by decide +kernel
#print axioms filtered74
end ShanDenseSemantics.FanoMinus.M2434Census
