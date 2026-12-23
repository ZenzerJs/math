import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt36 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80],(41,3)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 96],(41,2)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 68, 80, 96],(31,3)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 36, 72, 80, 96],(12,3)),([9, 17, 33, 65, 10, 34, 66, 12, 20, 68, 72, 80, 96],(43,5)),([9, 17, 33, 65, 10, 34, 66, 12, 36, 68, 72, 80, 96],(43,4)),([9, 17, 33, 65, 10, 34, 66, 20, 36, 68, 72, 80, 96],(33,5)),([9, 17, 33, 65, 10, 34, 12, 20, 36, 68, 72, 80, 96],(12,2)),([9, 17, 33, 65, 10, 66, 12, 20, 36, 68, 72, 80, 96],(21,4)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80],(36,3)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 96],(26,3)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 68, 80, 96],(36,2))]
theorem with36 : wt36.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
