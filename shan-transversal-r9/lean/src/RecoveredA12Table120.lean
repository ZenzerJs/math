import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl120 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72],(24,3)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 80],(34,2)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 96],(24,2)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 72, 80],(6,6)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 72, 96],(26,6)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 80, 96],(6,5)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 68, 72, 80],(46,12)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 68, 72, 96],(38,13)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 68, 80, 96],(38,12)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 72, 80, 96],(8,12))]
theorem A12wit120 : A12tbl120.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
