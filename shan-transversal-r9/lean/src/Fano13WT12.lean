import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt12 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 80, 96],(33,3)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 72, 80, 96],(14,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 68, 72, 80, 96],(23,4)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80],(38,3)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 96],(28,3)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 68, 80, 96],(38,2)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 36, 72, 80, 96],(8,2)),([9, 17, 33, 65, 10, 18, 34, 66, 20, 68, 72, 80, 96],(17,4)),([9, 17, 33, 65, 10, 18, 34, 66, 36, 68, 72, 80, 96],(2,4)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80],(51,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 96],(41,1)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 68, 80, 96],(36,1))]
theorem with12 : wt12.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
