import M2424RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2424Census
def exBlock10 : List (List Mask) := [[641, 832, 1154, 2180], [641, 1154, 2184, 3073], [641, 1154, 2184, 3076], [641, 1154, 2184, 3088], [641, 1154, 2184, 3136], [641, 770, 1154, 2184], [641, 772, 1154, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact10 : (exBlock10.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [[641, 1154, 2184, 3073], [641, 1154, 2184, 3076], [641, 1154, 2184, 3088], [641, 770, 1154, 2184], [641, 772, 1154, 2184]] := by decide +kernel
#print axioms exact10
end ShanDenseSemantics.FanoMinus.M2424Census
