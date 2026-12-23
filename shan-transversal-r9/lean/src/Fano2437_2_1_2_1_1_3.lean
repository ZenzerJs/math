import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_1_3 : CutState := ⟨14,[9248,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,10⟩
theorem w2437_empty_2_1_2_1_1_3 : frontier 4 2 w2437_state_2_1_2_1_1_3 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_1_3 : cutEval 4 w2437_state_2_1_2_1_1_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_1_2_1_1_3]
  rfl
#print axioms w2437_closed_2_1_2_1_1_3
end ShanDenseSearch
