import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock13 : List (List Mask) := [[641, 770, 1160, 2192], [641, 776, 1160, 2192], [641, 800, 1160, 2192], [641, 832, 1160, 2192], [641, 1160, 2240, 3073], [641, 1160, 2240, 3074], [641, 1160, 2240, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact13 : (exBlock13.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 770, 1160, 2192], [641, 776, 1160, 2192], [641, 800, 1160, 2192]] := by decide +kernel
#print axioms exact13
end ShanDenseSemantics.FanoMinus.M2424Census
