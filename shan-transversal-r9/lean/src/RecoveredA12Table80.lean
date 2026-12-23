import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl80 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 12, 20, 36, 72, 80, 96],(16,2)),([9, 17, 33, 65, 10, 18, 12, 20, 68, 72, 80, 96],(46,9)),([9, 17, 33, 65, 10, 18, 12, 36, 68, 72, 80, 96],(12,12)),([9, 17, 33, 65, 10, 18, 20, 36, 68, 72, 80, 96],(6,12)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72],(39,2)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 80],(29,3)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 96],(29,2)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 72, 80],(12,6)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 72, 96],(1,5)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 80, 96],(1,6))]
theorem A12wit80 : A12tbl80.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
