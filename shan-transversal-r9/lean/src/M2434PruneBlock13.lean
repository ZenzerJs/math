import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr13 : List (List Mask) := [[784, 1154, 2180, 3104], [784, 1154, 2180, 3136], [832, 1154, 2180, 3073], [832, 1154, 2180, 3080], [832, 1154, 2180, 3088], [832, 1154, 2180, 3136], [769, 1154, 2192, 3073]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered13 : (pr13.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r25] := by decide +kernel
#print axioms filtered13
end ShanDenseSemantics.FanoMinus.M2434Census
