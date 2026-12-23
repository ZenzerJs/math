import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt60 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(13,3)),([9, 17, 33, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(7,3)),([9, 17, 33, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(19,0)),([9, 17, 33, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(19,3)),([9, 17, 33, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(10,3)),([9, 17, 33, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(4,3)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(50,2)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(50,3)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(45,3)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(20,3)),([9, 17, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(52,4)),([9, 17, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(52,5))]
theorem with60 : wt60.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
