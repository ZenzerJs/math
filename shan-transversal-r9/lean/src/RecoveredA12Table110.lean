import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl110 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 34, 12, 36, 68, 72, 80, 96],(31,9)),([9, 17, 33, 65, 10, 34, 20, 36, 68, 72, 80, 96],(57,12)),([9, 17, 33, 65, 10, 66, 12, 20, 36, 68, 72, 80],(19,9)),([9, 17, 33, 65, 10, 66, 12, 20, 36, 68, 72, 96],(10,9)),([9, 17, 33, 65, 10, 66, 12, 20, 36, 68, 80, 96],(10,10)),([9, 17, 33, 65, 10, 66, 12, 20, 36, 72, 80, 96],(12,8)),([9, 17, 33, 65, 10, 66, 12, 20, 68, 72, 80, 96],(21,14)),([9, 17, 33, 65, 10, 66, 12, 36, 68, 72, 80, 96],(12,14)),([9, 17, 33, 65, 10, 66, 20, 36, 68, 72, 80, 96],(6,15)),([9, 17, 33, 65, 10, 12, 20, 36, 68, 72, 80, 96],(10,7))]
theorem A12wit110 : A12tbl110.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
