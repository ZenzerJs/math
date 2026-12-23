import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock6 : List (List Mask) := [[641, 832, 2178, 3136], [641, 770, 2184, 3073], [641, 770, 2184, 3074], [641, 770, 2184, 3076], [641, 770, 2184, 3088], [641, 770, 2184, 3136], [641, 776, 2184, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact6 : (exBlock6.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 770, 2184, 3074], [641, 770, 2184, 3088], [641, 776, 2184, 3073]] := by decide +kernel
#print axioms exact6
end ShanDenseSemantics.FanoMinus.M2424Census
