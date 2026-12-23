import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl450 : List (List Mask × (Nat × Nat)) := [([33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(18,15)),([33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(60,14)),([33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(54,14)),([33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(0,7)),([65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(0,11))]
theorem A12wit450 : A12tbl450.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
