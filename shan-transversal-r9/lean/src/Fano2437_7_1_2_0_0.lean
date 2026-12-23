import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_0_0 : CutState := ⟨15,[4609,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_7_1_2_0_0 : frontier 4 4 w2437_state_7_1_2_0_0 = [] := by decide +kernel
theorem w2437_closed_7_1_2_0_0 : cutEval 4 w2437_state_7_1_2_0_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_1_2_0_0]
  rfl
#print axioms w2437_closed_7_1_2_0_0
end ShanDenseSearch
