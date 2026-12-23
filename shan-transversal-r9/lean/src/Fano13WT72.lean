import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt72 : List (List Mask × (Nat × Nat)) := [([9, 17, 65, 10, 18, 34, 66, 20, 36, 68, 72, 80, 96],(47,5)),([9, 17, 65, 10, 18, 34, 12, 20, 36, 68, 72, 80, 96],(18,3)),([9, 17, 65, 10, 18, 66, 12, 20, 36, 68, 72, 80, 96],(49,4)),([9, 17, 65, 10, 34, 66, 12, 20, 36, 68, 72, 80, 96],(49,5)),([9, 17, 65, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(44,5)),([9, 17, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],(20,2)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(40,3)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(40,2)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(30,3)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(11,3)),([9, 33, 65, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(42,5)),([9, 33, 65, 10, 18, 34, 66, 12, 36, 68, 72, 80, 96],(42,4))]
theorem with72 : wt72.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
