import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl140 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 18, 34, 66, 36, 68, 72, 80, 96],(28,14)),([9, 17, 33, 65, 18, 34, 12, 20, 36, 68, 72, 80],(34,5)),([9, 17, 33, 65, 18, 34, 12, 20, 36, 68, 72, 96],(24,5)),([9, 17, 33, 65, 18, 34, 12, 20, 36, 68, 80, 96],(4,4)),([9, 17, 33, 65, 18, 34, 12, 20, 36, 72, 80, 96],(6,2)),([9, 17, 33, 65, 18, 34, 12, 20, 68, 72, 80, 96],(16,12)),([9, 17, 33, 65, 18, 34, 12, 36, 68, 72, 80, 96],(1,12)),([9, 17, 33, 65, 18, 34, 20, 36, 68, 72, 80, 96],(26,9)),([9, 17, 33, 65, 18, 66, 12, 20, 36, 68, 72, 80],(16,9)),([9, 17, 33, 65, 18, 66, 12, 20, 36, 68, 72, 96],(4,10))]
theorem A12wit140 : A12tbl140.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
