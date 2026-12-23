import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl130 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 18, 34, 66, 12, 36, 68, 72, 80],(28,13)),([9, 17, 33, 65, 18, 34, 66, 12, 36, 68, 72, 96],(31,12)),([9, 17, 33, 65, 18, 34, 66, 12, 36, 68, 80, 96],(28,12)),([9, 17, 33, 65, 18, 34, 66, 12, 36, 72, 80, 96],(59,12)),([9, 17, 33, 65, 18, 34, 66, 12, 68, 72, 80, 96],(8,15)),([9, 17, 33, 65, 18, 34, 66, 20, 36, 68, 72, 80],(36,8)),([9, 17, 33, 65, 18, 34, 66, 20, 36, 68, 72, 96],(26,8)),([9, 17, 33, 65, 18, 34, 66, 20, 36, 68, 80, 96],(26,7)),([9, 17, 33, 65, 18, 34, 66, 20, 36, 72, 80, 96],(28,9)),([9, 17, 33, 65, 18, 34, 66, 20, 68, 72, 80, 96],(8,14))]
theorem A12wit130 : A12tbl130.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
