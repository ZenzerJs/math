import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl50 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 20, 36, 68, 72, 80],(8,6)),([9, 17, 33, 65, 10, 18, 34, 20, 36, 68, 72, 96],(28,6)),([9, 17, 33, 65, 10, 18, 34, 20, 36, 68, 80, 96],(8,5)),([9, 17, 33, 65, 10, 18, 34, 20, 36, 72, 80, 96],(8,2)),([9, 17, 33, 65, 10, 18, 34, 20, 68, 72, 80, 96],(8,8)),([9, 17, 33, 65, 10, 18, 34, 36, 68, 72, 80, 96],(2,8)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72],(49,2)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 80],(44,2)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 96],(44,3)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 72, 80],(16,5))]
theorem A12wit50 : A12tbl50.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
