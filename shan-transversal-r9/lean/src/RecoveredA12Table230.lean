import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl230 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80],(52,12)),([9, 17, 65, 10, 18, 34, 66, 12, 36, 68, 72, 96],(40,12)),([9, 17, 65, 10, 18, 34, 66, 12, 36, 68, 80, 96],(40,13)),([9, 17, 65, 10, 18, 34, 66, 12, 36, 72, 80, 96],(22,12)),([9, 17, 65, 10, 18, 34, 66, 12, 68, 72, 80, 96],(22,14)),([9, 17, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80],(47,12)),([9, 17, 65, 10, 18, 34, 66, 20, 36, 68, 72, 96],(35,13)),([9, 17, 65, 10, 18, 34, 66, 20, 36, 68, 80, 96],(35,12)),([9, 17, 65, 10, 18, 34, 66, 20, 36, 72, 80, 96],(65,12)),([9, 17, 65, 10, 18, 34, 66, 20, 68, 72, 80, 96],(47,14))]
theorem A12wit230 : A12tbl230.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
