import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl290 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 96],(0,5)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 80, 96],(0,6)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80],(50,12)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 96],(42,12)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 68, 80, 96],(42,13)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 72, 80, 96],(13,12)),([9, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80],(40,8)),([9, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 96],(30,7)),([9, 33, 65, 10, 18, 34, 66, 12, 36, 68, 80, 96],(30,8)),([9, 33, 65, 10, 18, 34, 66, 12, 36, 72, 80, 96],(32,9))]
theorem A12wit290 : A12tbl290.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
