import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr70 : List (List Mask) := [[704, 776, 1154, 2180], [704, 784, 1154, 2180], [704, 1154, 2192, 3073], [704, 1154, 2192, 3076], [704, 1154, 2192, 3136], [704, 769, 1154, 2192], [704, 770, 1154, 2192]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered70 : (pr70.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [] := by decide +kernel
#print axioms filtered70
end ShanDenseSemantics.FanoMinus.M2434Census
