import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl200 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 10, 18, 12, 20, 36, 68, 72, 80, 96],(19,2)),([9, 17, 33, 10, 34, 66, 12, 20, 36, 68, 72, 80],(10,6)),([9, 17, 33, 10, 34, 66, 12, 20, 36, 68, 72, 96],(10,5)),([9, 17, 33, 10, 34, 66, 12, 20, 36, 68, 80, 96],(29,6)),([9, 17, 33, 10, 34, 66, 12, 20, 36, 72, 80, 96],(1,3)),([9, 17, 33, 10, 34, 66, 12, 20, 68, 72, 80, 96],(14,13)),([9, 17, 33, 10, 34, 66, 12, 36, 68, 72, 80, 96],(31,10)),([9, 17, 33, 10, 34, 66, 20, 36, 68, 72, 80, 96],(2,13)),([9, 17, 33, 10, 34, 12, 20, 36, 68, 72, 80, 96],(10,2)),([9, 17, 33, 10, 66, 12, 20, 36, 68, 72, 80, 96],(10,8))]
theorem A12wit200 : A12tbl200.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
