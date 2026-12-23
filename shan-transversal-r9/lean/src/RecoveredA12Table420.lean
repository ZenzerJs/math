import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl420 : List (List Mask × (Nat × Nat)) := [([17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(25,5)),([17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(3,4)),([17, 33, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(5,2)),([17, 33, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(15,12)),([17, 33, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(0,12)),([17, 33, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(25,9)),([17, 33, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(3,2)),([17, 33, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(63,12)),([17, 33, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(60,12)),([17, 33, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(66,9))]
theorem A12wit420 : A12tbl420.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
