import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl90 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 34, 66, 12, 20, 68, 72, 80],(51,12)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 68, 72, 96],(43,12)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 68, 80, 96],(43,13)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 72, 80, 96],(14,12)),([9, 17, 33, 65, 10, 34, 66, 12, 36, 68, 72, 80],(41,8)),([9, 17, 33, 65, 10, 34, 66, 12, 36, 68, 72, 96],(31,7)),([9, 17, 33, 65, 10, 34, 66, 12, 36, 68, 80, 96],(31,8)),([9, 17, 33, 65, 10, 34, 66, 12, 36, 72, 80, 96],(33,9)),([9, 17, 33, 65, 10, 34, 66, 12, 68, 72, 80, 96],(14,14)),([9, 17, 33, 65, 10, 34, 66, 20, 36, 68, 72, 80],(26,13))]
theorem A12wit90 : A12tbl90.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
