import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl360 : List (List Mask × (Nat × Nat)) := [([9, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(18,14)),([9, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(9,14)),([9, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(3,15)),([9, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(9,7)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72],(25,3)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80],(35,2)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 96],(25,2)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80],(5,6)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 96],(25,6)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 80, 96],(5,5))]
theorem A12wit360 : A12tbl360.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
