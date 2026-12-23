import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock4 : List (List Mask) := [[776, 1153, 2240, 3080], [776, 1153, 2240, 3088], [832, 1153, 2240, 3074], [832, 1153, 2240, 3080], [641, 770, 2178, 3073], [641, 770, 2178, 3076], [641, 770, 2178, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact4 : (exBlock4.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 770, 2178, 3080]] := by decide +kernel
#print axioms exact4
end ShanDenseSemantics.FanoMinus.M2424Census
