import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock3 : List (List Mask) := [[832, 1153, 2184, 3136], [769, 1153, 2240, 3074], [769, 1153, 2240, 3080], [770, 1153, 2240, 3074], [770, 1153, 2240, 3076], [770, 1153, 2240, 3080], [776, 1153, 2240, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact3 : (exBlock3.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact3
end ShanDenseSemantics.FanoMinus.M2424Census
