import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock14 : List (List Mask) := [[385, 642, 832, 1156, 2184], [385, 642, 1156, 2240, 3073], [385, 642, 1156, 2240, 3080], [385, 642, 772, 1156, 2240], [385, 642, 776, 1156, 2240], [385, 642, 832, 1156, 2240], [385, 642, 1160, 2192, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact14 : (exBlock14.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[385, 642, 1160, 2192, 3073]] := by decide +kernel
#print axioms exact14
end ShanDenseSemantics.FanoMinus.M2425Census
