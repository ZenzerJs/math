import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock8 : List (List Mask) := [[641, 770, 2240, 3076], [641, 770, 2240, 3080], [641, 776, 2240, 3073], [641, 776, 2240, 3074], [641, 776, 2240, 3080], [641, 776, 2240, 3088], [641, 832, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact8 : (exBlock8.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact8
end ShanDenseSemantics.FanoMinus.M2424Census
