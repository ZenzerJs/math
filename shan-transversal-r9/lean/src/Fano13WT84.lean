import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt84 : List (List Mask × (Nat × Nat)) := [([9, 33, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(32,5)),([9, 33, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(9,3)),([9, 33, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(39,5)),([9, 33, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(39,4)),([9, 33, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(29,5)),([9, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(11,2)),([9, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(20,4)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(35,3)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(25,3)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(35,2)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(5,3)),([17, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(37,5))]
theorem with84 : wt84.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
