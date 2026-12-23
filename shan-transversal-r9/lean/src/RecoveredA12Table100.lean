import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl100 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 34, 66, 20, 36, 68, 72, 96],(33,12)),([9, 17, 33, 65, 10, 34, 66, 20, 36, 68, 80, 96],(26,12)),([9, 17, 33, 65, 10, 34, 66, 20, 36, 72, 80, 96],(2,12)),([9, 17, 33, 65, 10, 34, 66, 20, 68, 72, 80, 96],(2,15)),([9, 17, 33, 65, 10, 34, 66, 36, 68, 72, 80, 96],(2,14)),([9, 17, 33, 65, 10, 34, 12, 20, 36, 68, 72, 80],(39,5)),([9, 17, 33, 65, 10, 34, 12, 20, 36, 68, 72, 96],(1,4)),([9, 17, 33, 65, 10, 34, 12, 20, 36, 68, 80, 96],(29,5)),([9, 17, 33, 65, 10, 34, 12, 20, 36, 72, 80, 96],(1,2)),([9, 17, 33, 65, 10, 34, 12, 20, 68, 72, 80, 96],(21,12))]
theorem A12wit100 : A12tbl100.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
