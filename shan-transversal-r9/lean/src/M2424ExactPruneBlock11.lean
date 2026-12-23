import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock11 : List (List Mask) := [[641, 776, 1154, 2184], [641, 784, 1154, 2184], [641, 832, 1154, 2184], [641, 1154, 2240, 3073], [641, 1154, 2240, 3076], [641, 1154, 2240, 3080], [641, 770, 1154, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact11 : (exBlock11.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 776, 1154, 2184], [641, 784, 1154, 2184]] := by decide +kernel
#print axioms exact11
end ShanDenseSemantics.FanoMinus.M2424Census
