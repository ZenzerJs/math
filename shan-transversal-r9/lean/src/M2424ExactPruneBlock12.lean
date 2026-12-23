import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock12 : List (List Mask) := [[641, 772, 1154, 2240], [641, 776, 1154, 2240], [641, 832, 1154, 2240], [641, 1160, 2192, 3073], [641, 1160, 2192, 3074], [641, 1160, 2192, 3104], [641, 1160, 2192, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact12 : (exBlock12.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 1160, 2192, 3073], [641, 1160, 2192, 3074], [641, 1160, 2192, 3104]] := by decide +kernel
#print axioms exact12
end ShanDenseSemantics.FanoMinus.M2424Census
