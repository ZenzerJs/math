import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl320 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 10, 18, 66, 20, 36, 68, 72, 80, 96],(1,16)),([9, 33, 65, 10, 18, 12, 20, 36, 68, 72, 80, 96],(10,12)),([9, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80],(39,8)),([9, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 96],(29,7)),([9, 33, 65, 10, 34, 66, 12, 20, 36, 68, 80, 96],(29,8)),([9, 33, 65, 10, 34, 66, 12, 20, 36, 72, 80, 96],(29,10)),([9, 33, 65, 10, 34, 66, 12, 20, 68, 72, 80, 96],(42,15)),([9, 33, 65, 10, 34, 66, 12, 36, 68, 72, 80, 96],(29,11)),([9, 33, 65, 10, 34, 66, 20, 36, 68, 72, 80, 96],(32,15)),([9, 33, 65, 10, 34, 12, 20, 36, 68, 72, 80, 96],(29,9))]
theorem A12wit320 : A12tbl320.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
