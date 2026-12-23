import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock16 : List (List Mask) := [[385, 642, 776, 1160, 2240], [385, 642, 784, 1160, 2240], [385, 642, 832, 1160, 2240], [385, 648, 1154, 2192, 3073], [385, 648, 1154, 2192, 3076], [385, 648, 1154, 2192, 3136], [385, 648, 1154, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact16 : (exBlock16.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[385, 648, 1154, 2192, 3073], [385, 648, 1154, 2192, 3076]] := by decide +kernel
#print axioms exact16
end ShanDenseSemantics.FanoMinus.M2425Census
