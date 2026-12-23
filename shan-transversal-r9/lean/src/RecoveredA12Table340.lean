import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl340 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 34, 66, 12, 20, 36, 68, 72, 80, 96],(29,14)),([9, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(40,5)),([9, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(0,4)),([9, 33, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(30,5)),([9, 33, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(0,2)),([9, 33, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(20,12)),([9, 33, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(30,9)),([9, 33, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(56,12)),([9, 33, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(9,2)),([9, 33, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(18,12))]
theorem A12wit340 : A12tbl340.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
