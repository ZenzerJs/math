import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl390 : List (List Mask × (Nat × Nat)) := [([17, 33, 65, 10, 18, 34, 12, 36, 68, 72, 80, 96],(0,13)),([17, 33, 65, 10, 18, 34, 20, 36, 68, 72, 80, 96],(25,10)),([17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80],(70,12)),([17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 96],(34,13)),([17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 80, 96],(34,12)),([17, 33, 65, 10, 18, 66, 12, 20, 36, 72, 80, 96],(4,13)),([17, 33, 65, 10, 18, 66, 12, 20, 68, 72, 80, 96],(45,15)),([17, 33, 65, 10, 18, 66, 12, 36, 68, 72, 80, 96],(8,16)),([17, 33, 65, 10, 18, 66, 20, 36, 68, 72, 80, 96],(34,15)),([17, 33, 65, 10, 18, 12, 20, 36, 68, 72, 80, 96],(4,12))]
theorem A12wit390 : A12tbl390.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
