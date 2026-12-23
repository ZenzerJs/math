import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl300 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 10, 18, 34, 66, 12, 68, 72, 80, 96],(13,14)),([9, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80],(25,13)),([9, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 96],(32,12)),([9, 33, 65, 10, 18, 34, 66, 20, 36, 68, 80, 96],(25,12)),([9, 33, 65, 10, 18, 34, 66, 20, 36, 72, 80, 96],(62,12)),([9, 33, 65, 10, 18, 34, 66, 20, 68, 72, 80, 96],(13,15)),([9, 33, 65, 10, 18, 34, 66, 36, 68, 72, 80, 96],(32,14)),([9, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80],(9,6)),([9, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 96],(9,5)),([9, 33, 65, 10, 18, 34, 12, 20, 36, 68, 80, 96],(60,6))]
theorem A12wit300 : A12tbl300.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
