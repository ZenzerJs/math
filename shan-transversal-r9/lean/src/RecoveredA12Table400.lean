import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl400 : List (List Mask × (Nat × Nat)) := [([17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80],(24,13)),([17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 96],(67,12)),([17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 80, 96],(24,12)),([17, 33, 65, 10, 34, 66, 12, 20, 36, 72, 80, 96],(55,13)),([17, 33, 65, 10, 34, 66, 12, 20, 68, 72, 80, 96],(6,16)),([17, 33, 65, 10, 34, 66, 12, 36, 68, 72, 80, 96],(30,15)),([17, 33, 65, 10, 34, 66, 20, 36, 68, 72, 80, 96],(24,15)),([17, 33, 65, 10, 34, 12, 20, 36, 68, 72, 80, 96],(55,12)),([17, 33, 65, 10, 66, 12, 20, 36, 68, 72, 80, 96],(4,15)),([17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80],(34,8))]
theorem A12wit400 : A12tbl400.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
