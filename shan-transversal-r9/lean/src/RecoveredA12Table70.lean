import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl70 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 66, 12, 68, 72, 80, 96],(23,14)),([9, 17, 33, 65, 10, 18, 66, 20, 36, 68, 72, 80],(48,12)),([9, 17, 33, 65, 10, 18, 66, 20, 36, 68, 72, 96],(36,13)),([9, 17, 33, 65, 10, 18, 66, 20, 36, 68, 80, 96],(36,12)),([9, 17, 33, 65, 10, 18, 66, 20, 36, 72, 80, 96],(17,12)),([9, 17, 33, 65, 10, 18, 66, 20, 68, 72, 80, 96],(17,14)),([9, 17, 33, 65, 10, 18, 66, 36, 68, 72, 80, 96],(17,15)),([9, 17, 33, 65, 10, 18, 12, 20, 36, 68, 72, 80],(16,4)),([9, 17, 33, 65, 10, 18, 12, 20, 36, 68, 72, 96],(49,5)),([9, 17, 33, 65, 10, 18, 12, 20, 36, 68, 80, 96],(44,5))]
theorem A12wit70 : A12tbl70.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
