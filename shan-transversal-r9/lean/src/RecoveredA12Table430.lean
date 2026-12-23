import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl430 : List (List Mask × (Nat × Nat)) := [([17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(15,9)),([17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(3,10)),([17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(3,9)),([17, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(5,8)),([17, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(15,14)),([17, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(0,15)),([17, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(5,14)),([17, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(3,8)),([17, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(63,14)),([17, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(9,15))]
theorem A12wit430 : A12tbl430.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
