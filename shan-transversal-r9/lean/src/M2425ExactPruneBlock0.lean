import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock0 : List (List Mask) := [[641, 770, 1154, 2180, 3073], [641, 770, 1154, 2180, 3080], [641, 770, 1154, 2180, 3136], [641, 776, 1154, 2180, 3073], [641, 776, 1154, 2180, 3080], [641, 776, 1154, 2180, 3088], [641, 776, 1154, 2180, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact0 : (exBlock0.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 770, 1154, 2180, 3080], [641, 776, 1154, 2180, 3073], [641, 776, 1154, 2180, 3080]] := by decide +kernel
#print axioms exact0
end ShanDenseSemantics.FanoMinus.M2425Census
