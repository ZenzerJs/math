import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr72 : List (List Mask) := [[385, 642, 1168, 2240], [385, 648, 1154, 2180], [385, 648, 1154, 2192], [385, 648, 1154, 2240], [385, 656, 1154, 2180], [385, 656, 1154, 2184], [385, 656, 1154, 2208]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered72 : (pr72.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r158,r159,r160,r161,r162] := by decide +kernel
#print axioms filtered72
end ShanDenseSemantics.FanoMinus.M2434Census
