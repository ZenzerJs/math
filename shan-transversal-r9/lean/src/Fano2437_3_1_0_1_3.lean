import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_1_3 : CutState := ⟨15,[4640,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720]),(true,[9218,9224,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_3_1_0_1_3 : frontier 4 4 w2437_state_3_1_0_1_3 = [] := by decide +kernel
theorem w2437_closed_3_1_0_1_3 : cutEval 4 w2437_state_3_1_0_1_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_3_1_0_1_3]
  rfl
#print axioms w2437_closed_3_1_0_1_3
end ShanDenseSearch
