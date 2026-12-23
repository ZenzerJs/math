import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl250 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 10, 18, 66, 12, 20, 36, 68, 80, 96],(44,8)),([9, 17, 65, 10, 18, 66, 12, 20, 36, 72, 80, 96],(44,10)),([9, 17, 65, 10, 18, 66, 12, 20, 68, 72, 80, 96],(44,11)),([9, 17, 65, 10, 18, 66, 12, 36, 68, 72, 80, 96],(52,15)),([9, 17, 65, 10, 18, 66, 20, 36, 68, 72, 80, 96],(47,15)),([9, 17, 65, 10, 18, 12, 20, 36, 68, 72, 80, 96],(44,9)),([9, 17, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80],(49,12)),([9, 17, 65, 10, 34, 66, 12, 20, 36, 68, 72, 96],(69,12)),([9, 17, 65, 10, 34, 66, 12, 20, 36, 68, 80, 96],(49,13)),([9, 17, 65, 10, 34, 66, 12, 20, 36, 72, 80, 96],(9,13))]
theorem A12wit250 : A12tbl250.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
