import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl60 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 72, 96],(21,6)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 80, 96],(16,6)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 68, 72, 80],(46,7)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 68, 72, 96],(51,8)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 68, 80, 96],(46,8)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 72, 80, 96],(48,9)),([9, 17, 33, 65, 10, 18, 66, 12, 36, 68, 72, 80],(53,12)),([9, 17, 33, 65, 10, 18, 66, 12, 36, 68, 72, 96],(41,12)),([9, 17, 33, 65, 10, 18, 66, 12, 36, 68, 80, 96],(41,13)),([9, 17, 33, 65, 10, 18, 66, 12, 36, 72, 80, 96],(23,12))]
theorem A12wit60 : A12tbl60.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
