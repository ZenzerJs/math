import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_1_2_1_1_0_0_0
import Fano2437_7_1_2_1_1_0_0_1
import Fano2437_7_1_2_1_1_0_0_2
import Fano2437_7_1_2_1_1_0_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_0_0 : CutState := ⟨13,[6145,9217,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,529]),(false,[161,289,545]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,10⟩
theorem w2437_kids_7_1_2_1_1_0_0 : frontier 4 1 w2437_state_7_1_2_1_1_0_0 = [w2437_state_7_1_2_1_1_0_0_0,w2437_state_7_1_2_1_1_0_0_1,w2437_state_7_1_2_1_1_0_0_2,w2437_state_7_1_2_1_1_0_0_3] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_0_0 : cutEval 4 w2437_state_7_1_2_1_1_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_1_2_1_1_0_0]
  simp [w2437_closed_7_1_2_1_1_0_0_0,w2437_closed_7_1_2_1_1_0_0_1,w2437_closed_7_1_2_1_1_0_0_2,w2437_closed_7_1_2_1_1_0_0_3]
#print axioms w2437_closed_7_1_2_1_1_0_0
end ShanDenseSearch
