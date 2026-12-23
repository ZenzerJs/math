import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_0_0_4 : CutState := ⟨14,[9248,4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10244,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,10⟩
theorem w2437_empty_6_1_2_0_0_4 : frontier 4 3 w2437_state_6_1_2_0_0_4 = [] := by decide +kernel
theorem w2437_closed_6_1_2_0_0_4 : cutEval 4 w2437_state_6_1_2_0_0_4 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_1_2_0_0_4]
  rfl
#print axioms w2437_closed_6_1_2_0_0_4
end ShanDenseSearch
