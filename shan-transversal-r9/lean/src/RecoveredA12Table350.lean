import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl350 : List (List Mask × (Nat × Nat)) := [([9, 33, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(67,9)),([9, 33, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(54,12)),([9, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(18,9)),([9, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(9,9)),([9, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(9,10)),([9, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(11,8)),([9, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(20,14)),([9, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(11,14)),([9, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(5,15)),([9, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(9,8))]
theorem A12wit350 : A12tbl350.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
