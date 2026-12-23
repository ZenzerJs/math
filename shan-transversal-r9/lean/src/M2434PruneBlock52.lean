import M2434RepTable
namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
def pr52 : List (List Mask) := [[642, 1153, 2184, 3076], [642, 1153, 2184, 3088], [642, 1153, 2184, 3136], [642, 769, 1153, 2184], [642, 772, 1153, 2184], [642, 776, 1153, 2184], [642, 784, 1153, 2184]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem filtered52 : (pr52.filter (fun W => !hasFourB (seed 5 3 ++ W))) = [r106,r107,r108,r109,r110,r111] := by decide +kernel
#print axioms filtered52
end ShanDenseSemantics.FanoMinus.M2434Census
