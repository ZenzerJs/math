import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl240 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 10, 18, 34, 66, 36, 68, 72, 80, 96],(22,15)),([9, 17, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80],(18,5)),([9, 17, 65, 10, 18, 34, 12, 20, 36, 68, 72, 96],(18,6)),([9, 17, 65, 10, 18, 34, 12, 20, 36, 68, 80, 96],(63,6)),([9, 17, 65, 10, 18, 34, 12, 20, 36, 72, 80, 96],(15,3)),([9, 17, 65, 10, 18, 34, 12, 20, 68, 72, 80, 96],(45,10)),([9, 17, 65, 10, 18, 34, 12, 36, 68, 72, 80, 96],(11,13)),([9, 17, 65, 10, 18, 34, 20, 36, 68, 72, 80, 96],(5,13)),([9, 17, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80],(44,7)),([9, 17, 65, 10, 18, 66, 12, 20, 36, 68, 72, 96],(49,8))]
theorem A12wit240 : A12tbl240.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
