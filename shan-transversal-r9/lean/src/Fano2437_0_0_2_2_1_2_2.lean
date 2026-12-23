import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_0_2_2_1_2_2_0
import Fano2437_0_0_2_2_1_2_2_1
import Fano2437_0_0_2_2_1_2_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_1_2_2 : CutState := ⟨13,[6176,8720,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,1034]),(false,[146,274,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[2128]),(false,[])],1,10⟩
theorem w2437_kids_0_0_2_2_1_2_2 : frontier 4 1 w2437_state_0_0_2_2_1_2_2 = [w2437_state_0_0_2_2_1_2_2_0,w2437_state_0_0_2_2_1_2_2_1,w2437_state_0_0_2_2_1_2_2_2] := by decide +kernel
theorem w2437_closed_0_0_2_2_1_2_2 : cutEval 4 w2437_state_0_0_2_2_1_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_0_2_2_1_2_2]
  simp [w2437_closed_0_0_2_2_1_2_2_0,w2437_closed_0_0_2_2_1_2_2_1,w2437_closed_0_0_2_2_1_2_2_2]
#print axioms w2437_closed_0_0_2_2_1_2_2
end ShanDenseSearch
