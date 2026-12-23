import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock7 : List (List Mask) := [[641, 776, 2184, 3074], [641, 776, 2184, 3136], [641, 784, 2184, 3074], [641, 784, 2184, 3136], [641, 832, 2184, 3136], [641, 770, 2240, 3073], [641, 770, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact7 : (exBlock7.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 776, 2184, 3074], [641, 784, 2184, 3074]] := by decide +kernel
#print axioms exact7
end ShanDenseSemantics.FanoMinus.M2424Census
