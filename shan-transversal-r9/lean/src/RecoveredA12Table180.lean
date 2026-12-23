import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl180 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 10, 18, 34, 66, 20, 36, 68, 72, 80],(7,6)),([9, 17, 33, 10, 18, 34, 66, 20, 36, 68, 72, 96],(27,6)),([9, 17, 33, 10, 18, 34, 66, 20, 36, 68, 80, 96],(7,5)),([9, 17, 33, 10, 18, 34, 66, 20, 36, 72, 80, 96],(7,2)),([9, 17, 33, 10, 18, 34, 66, 20, 68, 72, 80, 96],(7,8)),([9, 17, 33, 10, 18, 34, 66, 36, 68, 72, 80, 96],(58,8)),([9, 17, 33, 10, 18, 34, 12, 20, 36, 68, 72, 80],(18,1)),([9, 17, 33, 10, 18, 34, 12, 20, 36, 68, 72, 96],(9,1)),([9, 17, 33, 10, 18, 34, 12, 20, 36, 68, 80, 96],(3,1)),([9, 17, 33, 10, 18, 34, 12, 20, 36, 72, 80, 96],(0,0))]
theorem A12wit180 : A12tbl180.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
