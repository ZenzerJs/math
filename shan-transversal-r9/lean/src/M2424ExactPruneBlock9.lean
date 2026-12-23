import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock9 : List (List Mask) := [[641, 832, 2240, 3074], [641, 832, 2240, 3080], [641, 1154, 2180, 3073], [641, 1154, 2180, 3080], [641, 1154, 2180, 3136], [641, 770, 1154, 2180], [641, 776, 1154, 2180]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact9 : (exBlock9.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 1154, 2180, 3073], [641, 1154, 2180, 3080], [641, 770, 1154, 2180], [641, 776, 1154, 2180]] := by decide +kernel
#print axioms exact9
end ShanDenseSemantics.FanoMinus.M2424Census
