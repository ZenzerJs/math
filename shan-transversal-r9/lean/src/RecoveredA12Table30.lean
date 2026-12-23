import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl30 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 66, 36, 68, 72, 80],(2,10)),([9, 17, 33, 65, 10, 18, 34, 66, 36, 68, 72, 96],(2,9)),([9, 17, 33, 65, 10, 18, 34, 66, 36, 68, 80, 96],(58,9)),([9, 17, 33, 65, 10, 18, 34, 66, 36, 72, 80, 96],(2,7)),([9, 17, 33, 65, 10, 18, 34, 66, 68, 72, 80, 96],(2,11)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72],(39,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 80],(34,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 96],(24,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 72, 80],(16,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 72, 96],(1,1))]
theorem A12wit30 : A12tbl30.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
