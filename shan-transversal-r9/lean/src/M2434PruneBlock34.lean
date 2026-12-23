import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr34 : List (List Mask) := [[641, 1154, 2192, 3073], [641, 1154, 2192, 3076], [641, 1154, 2192, 3080], [641, 1154, 2192, 3104], [641, 1154, 2192, 3136], [641, 770, 1154, 2192], [641, 772, 1154, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered34 : (pr34.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r63,r64,r65,r66,r67,r68] := by decide +kernel
#print axioms filtered34
end ShanDenseSemantics.FanoMinus.M2434Census
