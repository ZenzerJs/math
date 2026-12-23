import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr51 : List (List Mask) := [[642, 1153, 2180, 3136], [642, 769, 1153, 2180], [642, 772, 1153, 2180], [642, 776, 1153, 2180], [642, 784, 1153, 2180], [642, 832, 1153, 2180], [642, 1153, 2184, 3074]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered51 : (pr51.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r101,r102,r103,r104,r105] := by decide +kernel
#print axioms filtered51
end ShanDenseSemantics.FanoMinus.M2434Census
