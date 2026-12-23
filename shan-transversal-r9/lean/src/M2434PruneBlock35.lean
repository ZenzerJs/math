import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr35 : List (List Mask) := [[641, 776, 1154, 2192], [641, 784, 1154, 2192], [641, 800, 1154, 2192], [641, 832, 1154, 2192], [641, 1154, 2240, 3073], [641, 1154, 2240, 3076], [641, 1154, 2240, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered35 : (pr35.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r69,r70,r71] := by decide +kernel
#print axioms filtered35
end ShanDenseSemantics.FanoMinus.M2434Census
