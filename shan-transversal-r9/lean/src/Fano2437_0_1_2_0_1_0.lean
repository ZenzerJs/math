import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_0_1_0 : CutState := ⟨14,[8706,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_empty_0_1_2_0_1_0 : frontier 4 3 w2437_state_0_1_2_0_1_0 = [] := by decide +kernel
theorem w2437_closed_0_1_2_0_1_0 : cutEval 4 w2437_state_0_1_2_0_1_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_1_2_0_1_0]
  rfl
#print axioms w2437_closed_0_1_2_0_1_0
end ShanDenseSearch
