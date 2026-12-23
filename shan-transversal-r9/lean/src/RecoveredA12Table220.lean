import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl220 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72],(50,2)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80],(45,2)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 96],(45,3)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80],(15,5)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 72, 96],(20,6)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 80, 96],(15,6)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80],(45,7)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 68, 72, 96],(50,8)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 68, 80, 96],(45,8)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 72, 80, 96],(47,9))]
theorem A12wit220 : A12tbl220.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
