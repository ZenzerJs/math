import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt96 : List (List Mask × (Nat × Nat)) := [([17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(27,5)),([17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(37,4)),([17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(3,3)),([17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(34,5)),([17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(24,5)),([17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(34,4)),([17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(5,2)),([17, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(15,4)),([33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(0,4))]
theorem with96 : wt96.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
