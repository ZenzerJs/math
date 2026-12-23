import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl270 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 18, 34, 66, 12, 36, 68, 72, 80, 96],(7,16)),([9, 17, 65, 18, 34, 66, 20, 36, 68, 72, 80, 96],(35,15)),([9, 17, 65, 18, 34, 12, 20, 36, 68, 72, 80, 96],(64,12)),([9, 17, 65, 18, 66, 12, 20, 36, 68, 72, 80, 96],(44,14)),([9, 17, 65, 34, 66, 12, 20, 36, 68, 72, 80, 96],(19,15)),([9, 17, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(15,4)),([9, 17, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(50,5)),([9, 17, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(45,5)),([9, 17, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(15,2)),([9, 17, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(45,9))]
theorem A12wit270 : A12tbl270.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
