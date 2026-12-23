import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def wt48 : List (List Mask × (Nat × Nat)) := [([9, 17, 33, 65, 18, 34, 66, 12, 20, 36, 72, 80, 96],(6,3)),([9, 17, 33, 65, 18, 34, 66, 12, 20, 68, 72, 80, 96],(38,5)),([9, 17, 33, 65, 18, 34, 66, 12, 36, 68, 72, 80, 96],(28,5)),([9, 17, 33, 65, 18, 34, 66, 20, 36, 68, 72, 80, 96],(38,4)),([9, 17, 33, 65, 18, 34, 12, 20, 36, 68, 72, 80, 96],(6,2)),([9, 17, 33, 65, 18, 66, 12, 20, 36, 68, 72, 80, 96],(16,4)),([9, 17, 33, 65, 34, 66, 12, 20, 36, 68, 72, 80, 96],(1,4)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80],(50,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 72, 96],(40,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 68, 80, 96],(35,1)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 36, 72, 80, 96],(22,0)),([9, 17, 33, 10, 18, 34, 66, 12, 20, 68, 72, 80, 96],(22,3))]
theorem with48 : wt48.all (fun p => witness aMaps aReps aAxes p.1 p.2) = true := by decide +kernel
end ShanDenseSearch.Fano13
