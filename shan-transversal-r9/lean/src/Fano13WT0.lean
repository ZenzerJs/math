import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt0 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72],(53,0)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80],(48,0)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 96],(33,0)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80],(53,1)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 96],(43,1)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 80, 96],(38,1)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80],(53,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 96],(53,3)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 80, 96],(48,3)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 72, 80, 96],(23,2)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80],(43,3)),([9, 17, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 96],(43,2))]
theorem with0 : wt0.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
