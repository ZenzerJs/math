import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl160 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 34, 66, 12, 20, 68, 72, 80, 96],(16,15)),([9, 17, 33, 65, 34, 66, 12, 36, 68, 72, 80, 96],(1,14)),([9, 17, 33, 65, 34, 66, 20, 36, 68, 72, 80, 96],(26,14)),([9, 17, 33, 65, 34, 12, 20, 36, 68, 72, 80, 96],(1,7)),([9, 17, 33, 65, 66, 12, 20, 36, 68, 72, 80, 96],(1,11)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72],(40,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 80],(35,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 96],(25,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 72, 80],(15,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 72, 96],(0,1))]
theorem A12wit160 : A12tbl160.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
