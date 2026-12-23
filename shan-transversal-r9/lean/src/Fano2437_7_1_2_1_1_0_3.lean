import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_0_3 : CutState := ⟨13,[6176,9217,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,529,2065,4113]),(false,[161,289,545]),(false,[138]),(false,[146]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164]),(false,[]),(false,[]),(false,[224,1120,8288])],1,10⟩
theorem w2437_empty_7_1_2_1_1_0_3 : frontier 4 1 w2437_state_7_1_2_1_1_0_3 = [] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_0_3 : cutEval 4 w2437_state_7_1_2_1_1_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_7_1_2_1_1_0_3]
  rfl
#print axioms w2437_closed_7_1_2_1_1_0_3
end ShanDenseSearch
