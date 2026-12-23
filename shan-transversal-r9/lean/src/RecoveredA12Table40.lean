import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl40 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 80, 96],(6,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 68, 72, 80],(17,5)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 68, 72, 96],(23,6)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 68, 80, 96],(17,6)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 72, 80, 96],(17,2)),([9, 17, 33, 65, 10, 18, 34, 12, 36, 68, 72, 80],(14,6)),([9, 17, 33, 65, 10, 18, 34, 12, 36, 68, 72, 96],(2,5)),([9, 17, 33, 65, 10, 18, 34, 12, 36, 68, 80, 96],(2,6)),([9, 17, 33, 65, 10, 18, 34, 12, 36, 72, 80, 96],(2,2)),([9, 17, 33, 65, 10, 18, 34, 12, 68, 72, 80, 96],(14,8))]
theorem A12wit40 : A12tbl40.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
