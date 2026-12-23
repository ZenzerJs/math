import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl170 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 80, 96],(5,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 68, 72, 80],(22,5)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 68, 72, 96],(22,6)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 68, 80, 96],(47,6)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 72, 80, 96],(22,2)),([9, 17, 33, 10, 18, 34, 66, 12, 36, 68, 72, 80],(13,6)),([9, 17, 33, 10, 18, 34, 66, 12, 36, 68, 72, 96],(13,5)),([9, 17, 33, 10, 18, 34, 66, 12, 36, 68, 80, 96],(32,6)),([9, 17, 33, 10, 18, 34, 66, 12, 36, 72, 80, 96],(13,2)),([9, 17, 33, 10, 18, 34, 66, 12, 68, 72, 80, 96],(13,8))]
theorem A12wit170 : A12tbl170.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
