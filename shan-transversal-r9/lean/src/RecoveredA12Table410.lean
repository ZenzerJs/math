import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl410 : List (List Mask × (Nat × Nat)) := [([17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 96],(24,8)),([17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 80, 96],(24,7)),([17, 33, 65, 18, 34, 66, 12, 20, 36, 72, 80, 96],(24,10)),([17, 33, 65, 18, 34, 66, 12, 20, 68, 72, 80, 96],(37,15)),([17, 33, 65, 18, 34, 66, 12, 36, 68, 72, 80, 96],(27,15)),([17, 33, 65, 18, 34, 66, 20, 36, 68, 72, 80, 96],(24,11)),([17, 33, 65, 18, 34, 12, 20, 36, 68, 72, 80, 96],(24,9)),([17, 33, 65, 18, 66, 12, 20, 36, 68, 72, 80, 96],(4,14)),([17, 33, 65, 34, 66, 12, 20, 36, 68, 72, 80, 96],(24,14)),([17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(35,5))]
theorem A12wit410 : A12tbl410.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
