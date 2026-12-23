import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock4 : List (List Mask) := [[641, 832, 1154, 2184, 3076], [641, 832, 1154, 2184, 3088], [641, 832, 1154, 2184, 3136], [641, 770, 1154, 2240, 3073], [641, 770, 1154, 2240, 3076], [641, 770, 1154, 2240, 3080], [641, 772, 1154, 2240, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact4 : (exBlock4.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact4
end ShanDenseSemantics.FanoMinus.M2425Census
