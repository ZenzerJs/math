import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl0 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68],(24,0)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72],(42,1)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 80],(37,1)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 96],(27,1)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72],(52,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 80],(47,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 96],(47,3)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 72, 80],(17,4)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 72, 96],(52,5)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 80, 96],(47,5))]
theorem A12wit0 : A12tbl0.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
