import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl330 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 10, 66, 12, 20, 36, 68, 72, 80, 96],(10,14)),([9, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80],(29,13)),([9, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 96],(29,12)),([9, 33, 65, 18, 34, 66, 12, 20, 36, 68, 80, 96],(66,12)),([9, 33, 65, 18, 34, 66, 12, 20, 36, 72, 80, 96],(54,13)),([9, 33, 65, 18, 34, 66, 12, 20, 68, 72, 80, 96],(2,16)),([9, 33, 65, 18, 34, 66, 12, 36, 68, 72, 80, 96],(29,15)),([9, 33, 65, 18, 34, 66, 20, 36, 68, 72, 80, 96],(25,15)),([9, 33, 65, 18, 34, 12, 20, 36, 68, 72, 80, 96],(61,12)),([9, 33, 65, 18, 66, 12, 20, 36, 68, 72, 80, 96],(10,15))]
theorem A12wit330 : A12tbl330.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
