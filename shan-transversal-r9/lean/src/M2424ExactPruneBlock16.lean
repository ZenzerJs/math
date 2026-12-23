import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock16 : List (List Mask) := [[385, 642, 1156, 2184], [385, 642, 1156, 2240], [385, 642, 1160, 2192], [385, 642, 1160, 2240], [385, 648, 1154, 2192], [385, 648, 1154, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact16 : (exBlock16.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[385, 642, 1156, 2184], [385, 642, 1160, 2192], [385, 648, 1154, 2192]] := by decide +kernel
#print axioms exact16
end ShanDenseSemantics.FanoMinus.M2424Census
