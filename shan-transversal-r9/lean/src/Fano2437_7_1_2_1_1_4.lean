import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_4 : CutState := ⟨14,[9248,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138]),(false,[146,1042,8210]),(false,[162]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224])],2,10⟩
theorem w2437_empty_7_1_2_1_1_4 : frontier 4 3 w2437_state_7_1_2_1_1_4 = [] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_4 : cutEval 4 w2437_state_7_1_2_1_1_4 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_1_2_1_1_4]
  rfl
#print axioms w2437_closed_7_1_2_1_1_4
end ShanDenseSearch
