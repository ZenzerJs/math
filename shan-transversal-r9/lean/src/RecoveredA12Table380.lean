import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl380 : List (List Mask × (Nat × Nat)) := [([17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 96],(25,8)),([17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 80, 96],(25,7)),([17, 33, 65, 10, 18, 34, 66, 20, 36, 72, 80, 96],(27,9)),([17, 33, 65, 10, 18, 34, 66, 20, 68, 72, 80, 96],(7,14)),([17, 33, 65, 10, 18, 34, 66, 36, 68, 72, 80, 96],(27,14)),([17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80],(3,6)),([17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 96],(54,6)),([17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 80, 96],(3,5)),([17, 33, 65, 10, 18, 34, 12, 20, 36, 72, 80, 96],(3,3)),([17, 33, 65, 10, 18, 34, 12, 20, 68, 72, 80, 96],(7,13))]
theorem A12wit380 : A12tbl380.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
