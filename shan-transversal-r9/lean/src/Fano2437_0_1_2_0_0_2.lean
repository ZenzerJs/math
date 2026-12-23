import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_0_0_2 : CutState := ⟨14,[8736,4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10244,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,1058]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,10⟩
theorem w2437_empty_0_1_2_0_0_2 : frontier 4 3 w2437_state_0_1_2_0_0_2 = [] := by decide +kernel
theorem w2437_closed_0_1_2_0_0_2 : cutEval 4 w2437_state_0_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_1_2_0_0_2]
  rfl
#print axioms w2437_closed_0_1_2_0_0_2
end ShanDenseSearch
