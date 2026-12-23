import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr14 : List (List Mask) := [[769, 1154, 2192, 3076], [769, 1154, 2192, 3080], [769, 1154, 2192, 3104], [769, 1154, 2192, 3136], [770, 1154, 2192, 3073], [770, 1154, 2192, 3076], [770, 1154, 2192, 3080]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered14 : (pr14.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r26,r27,r28] := by decide +kernel
#print axioms filtered14
end ShanDenseSemantics.FanoMinus.M2434Census
