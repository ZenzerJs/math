import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl310 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 10, 18, 34, 12, 20, 36, 72, 80, 96],(0,3)),([9, 33, 65, 10, 18, 34, 12, 20, 68, 72, 80, 96],(13,13)),([9, 33, 65, 10, 18, 34, 12, 36, 68, 72, 80, 96],(30,10)),([9, 33, 65, 10, 18, 34, 20, 36, 68, 72, 80, 96],(56,13)),([9, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80],(71,12)),([9, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 96],(39,12)),([9, 33, 65, 10, 18, 66, 12, 20, 36, 68, 80, 96],(39,13)),([9, 33, 65, 10, 18, 66, 12, 20, 36, 72, 80, 96],(10,13)),([9, 33, 65, 10, 18, 66, 12, 20, 68, 72, 80, 96],(50,15)),([9, 33, 65, 10, 18, 66, 12, 36, 68, 72, 80, 96],(39,15))]
theorem A12wit310 : A12tbl310.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
