import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl20 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72],(27,3)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 80],(37,2)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 96],(27,2)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 72, 80],(37,5)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 72, 96],(27,5)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 80, 96],(7,4)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 68, 72, 80],(17,9)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 68, 72, 96],(7,10)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 68, 80, 96],(7,9)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 72, 80, 96],(7,7))]
theorem A12wit20 : A12tbl20.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
