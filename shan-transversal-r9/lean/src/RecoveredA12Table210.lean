import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl210 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 18, 34, 66, 12, 20, 36, 68, 72, 80],(4,6)),([9, 17, 33, 18, 34, 66, 12, 20, 36, 68, 72, 96],(24,6)),([9, 17, 33, 18, 34, 66, 12, 20, 36, 68, 80, 96],(4,5)),([9, 17, 33, 18, 34, 66, 12, 20, 36, 72, 80, 96],(4,3)),([9, 17, 33, 18, 34, 66, 12, 20, 68, 72, 80, 96],(8,13)),([9, 17, 33, 18, 34, 66, 12, 36, 68, 72, 80, 96],(1,13)),([9, 17, 33, 18, 34, 66, 20, 36, 68, 72, 80, 96],(26,10)),([9, 17, 33, 18, 34, 12, 20, 36, 68, 72, 80, 96],(4,2)),([9, 17, 33, 18, 66, 12, 20, 36, 68, 72, 80, 96],(4,8)),([9, 17, 33, 34, 66, 12, 20, 36, 68, 72, 80, 96],(55,8))]
theorem A12wit210 : A12tbl210.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
