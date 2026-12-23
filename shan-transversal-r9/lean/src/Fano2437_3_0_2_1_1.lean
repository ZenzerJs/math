import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_2_1_1 : CutState := ⟨15,[4610,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9218,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_3_0_2_1_1 : frontier 4 4 w2437_state_3_0_2_1_1 = [] := by decide +kernel
theorem w2437_closed_3_0_2_1_1 : cutEval 4 w2437_state_3_0_2_1_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_3_0_2_1_1]
  rfl
#print axioms w2437_closed_3_0_2_1_1
end ShanDenseSearch
