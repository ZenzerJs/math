import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr12 : List (List Mask) := [[776, 1154, 2180, 3073], [776, 1154, 2180, 3080], [776, 1154, 2180, 3088], [776, 1154, 2180, 3136], [784, 1154, 2180, 3073], [784, 1154, 2180, 3080], [784, 1154, 2180, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered12 : (pr12.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r21,r22,r23,r24] := by decide +kernel
#print axioms filtered12
end ShanDenseSemantics.FanoMinus.M2434Census
