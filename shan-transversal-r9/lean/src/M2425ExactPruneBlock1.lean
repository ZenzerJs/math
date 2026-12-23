import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock1 : List (List Mask) := [[641, 832, 1154, 2180, 3073], [641, 832, 1154, 2180, 3080], [641, 832, 1154, 2180, 3136], [641, 770, 1154, 2184, 3073], [641, 770, 1154, 2184, 3076], [641, 770, 1154, 2184, 3088], [641, 770, 1154, 2184, 3136]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact1 : (exBlock1.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 770, 1154, 2184, 3088]] := by decide +kernel
#print axioms exact1
end ShanDenseSemantics.FanoMinus.M2425Census
