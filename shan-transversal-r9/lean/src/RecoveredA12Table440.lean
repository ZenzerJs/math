import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl440 : List (List Mask × (Nat × Nat)) := [([17, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(3,14)),([17, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(3,7)),([33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(0,10)),([33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(0,9)),([33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(54,9)),([33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(0,8)),([33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(15,15)),([33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(0,14)),([33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(25,14)),([33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(54,8))]
theorem A12wit440 : A12tbl440.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
