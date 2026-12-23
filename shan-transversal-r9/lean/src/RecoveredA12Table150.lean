import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl150 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 18, 66, 12, 20, 36, 68, 80, 96],(4,9)),([9, 17, 33, 65, 18, 66, 12, 20, 36, 72, 80, 96],(6,8)),([9, 17, 33, 65, 18, 66, 12, 20, 68, 72, 80, 96],(16,14)),([9, 17, 33, 65, 18, 66, 12, 36, 68, 72, 80, 96],(1,15)),([9, 17, 33, 65, 18, 66, 20, 36, 68, 72, 80, 96],(6,14)),([9, 17, 33, 65, 18, 12, 20, 36, 68, 72, 80, 96],(4,7)),([9, 17, 33, 65, 34, 66, 12, 20, 36, 68, 72, 80],(1,10)),([9, 17, 33, 65, 34, 66, 12, 20, 36, 68, 72, 96],(1,9)),([9, 17, 33, 65, 34, 66, 12, 20, 36, 68, 80, 96],(55,9)),([9, 17, 33, 65, 34, 66, 12, 20, 36, 72, 80, 96],(1,8))]
theorem A12wit150 : A12tbl150.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
