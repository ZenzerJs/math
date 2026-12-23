import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl280 : List (List Mask × (Nat × Nat)) := [([9, 17, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(11,12)),([9, 17, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(5,12)),([9, 17, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(18,2)),([9, 17, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(70,9)),([9, 17, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(9,12)),([9, 17, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(3,12)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72],(40,2)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80],(30,3)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 96],(30,2)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80],(11,6))]
theorem A12wit280 : A12tbl280.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
