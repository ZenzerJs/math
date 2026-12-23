import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl10 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72],(42,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 80],(32,3)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 96],(32,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 72, 80],(42,5)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 72, 96],(2,4)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 80, 96],(32,5)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 68, 72, 80],(22,9)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 68, 72, 96],(13,9)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 68, 80, 96],(13,10)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 72, 80, 96],(13,7))]
theorem A12wit10 : A12tbl10.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
