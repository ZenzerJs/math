import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl370 : List (List Mask × (Nat × Nat)) := [([17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80],(45,12)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 96],(37,13)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 80, 96],(37,12)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 72, 80, 96],(7,12)),([17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80],(27,13)),([17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 96],(30,12)),([17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 80, 96],(27,12)),([17, 33, 65, 10, 18, 34, 66, 12, 36, 72, 80, 96],(58,12)),([17, 33, 65, 10, 18, 34, 66, 12, 68, 72, 80, 96],(7,15)),([17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80],(35,8))]
theorem A12wit370 : A12tbl370.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
