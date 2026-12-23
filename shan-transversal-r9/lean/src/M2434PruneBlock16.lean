import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr16 : List (List Mask) := [[832, 1154, 2192, 3073], [832, 1154, 2192, 3076], [832, 1154, 2192, 3136], [769, 1154, 2240, 3073], [769, 1154, 2240, 3076], [769, 1154, 2240, 3080], [769, 1154, 2240, 3088]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered16 : (pr16.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered16
end ShanDenseSemantics.FanoMinus.M2434Census
