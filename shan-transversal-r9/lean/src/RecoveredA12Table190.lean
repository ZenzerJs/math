import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def A12tbl190 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 10, 18, 34, 12, 20, 68, 72, 80, 96],(17,3)),([9, 17, 33, 10, 18, 34, 12, 36, 68, 72, 80, 96],(2,3)),([9, 17, 33, 10, 18, 34, 20, 36, 68, 72, 80, 96],(7,3)),([9, 17, 33, 10, 18, 66, 12, 20, 36, 68, 72, 80],(19,5)),([9, 17, 33, 10, 18, 66, 12, 20, 36, 68, 72, 96],(19,6)),([9, 17, 33, 10, 18, 66, 12, 20, 36, 68, 80, 96],(44,6)),([9, 17, 33, 10, 18, 66, 12, 20, 36, 72, 80, 96],(16,3)),([9, 17, 33, 10, 18, 66, 12, 20, 68, 72, 80, 96],(46,10)),([9, 17, 33, 10, 18, 66, 12, 36, 68, 72, 80, 96],(12,13)),([9, 17, 33, 10, 18, 66, 20, 36, 68, 72, 80, 96],(6,13))]
theorem A12wit190 : A12tbl190.all (fun t=>witness AM AR aAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
