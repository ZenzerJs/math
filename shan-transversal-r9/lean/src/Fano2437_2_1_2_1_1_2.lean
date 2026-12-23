import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_1_2 : CutState := ⟨14,[9232,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_2_1_2_1_1_2 : frontier 4 2 w2437_state_2_1_2_1_1_2 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_1_2 : cutEval 4 w2437_state_2_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_1_2_1_1_2]
  rfl
#print axioms w2437_closed_2_1_2_1_1_2
end ShanDenseSearch
