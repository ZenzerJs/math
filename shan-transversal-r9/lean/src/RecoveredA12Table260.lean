import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl260 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 10, 34, 66, 12, 20, 68, 72, 80, 96],(49,15)),([9, 17, 65, 10, 34, 66, 12, 36, 68, 72, 80, 96],(40,15)),([9, 17, 65, 10, 34, 66, 20, 36, 68, 72, 80, 96],(0,16)),([9, 17, 65, 10, 34, 12, 20, 36, 68, 72, 80, 96],(19,12)),([9, 17, 65, 10, 66, 12, 20, 36, 68, 72, 80, 96],(19,14)),([9, 17, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80],(44,12)),([9, 17, 65, 18, 34, 66, 12, 20, 36, 68, 72, 96],(44,13)),([9, 17, 65, 18, 34, 66, 12, 20, 36, 68, 80, 96],(68,12)),([9, 17, 65, 18, 34, 66, 12, 20, 36, 72, 80, 96],(3,13)),([9, 17, 65, 18, 34, 66, 12, 20, 68, 72, 80, 96],(44,15))]
theorem A12wit260 : A12tbl260.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
