import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr32 : List (List Mask) := [[641, 1154, 2180, 3136], [641, 770, 1154, 2180], [641, 776, 1154, 2180], [641, 784, 1154, 2180], [641, 832, 1154, 2180], [641, 1154, 2184, 3073], [641, 1154, 2184, 3076]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered32 : (pr32.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r53,r54,r55,r56,r57] := by decide +kernel
#print axioms filtered32
end ShanDenseSemantics.FanoMinus.M2434Census
