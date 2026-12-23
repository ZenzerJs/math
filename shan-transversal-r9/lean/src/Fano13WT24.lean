import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt24 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 12, 20, 36, 72, 80, 96],(23,0)),([9, 17, 33, 65, 10, 18, 34, 12, 20, 68, 72, 80, 96],(23,3)),([9, 17, 33, 65, 10, 18, 34, 12, 36, 68, 72, 80, 96],(14,3)),([9, 17, 33, 65, 10, 18, 34, 20, 36, 68, 72, 80, 96],(8,3)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80],(51,2)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 96],(51,3)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 68, 80, 96],(46,3)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 36, 72, 80, 96],(21,3)),([9, 17, 33, 65, 10, 18, 66, 12, 20, 68, 72, 80, 96],(53,4)),([9, 17, 33, 65, 10, 18, 66, 12, 36, 68, 72, 80, 96],(53,5)),([9, 17, 33, 65, 10, 18, 66, 20, 36, 68, 72, 80, 96],(48,5)),([9, 17, 33, 65, 10, 18, 12, 20, 36, 68, 72, 80, 96],(21,2))]
theorem with24 : wt24.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
