import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_4_1_1 : CutState := ⟨15,[4640,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9224]),(true,[6145,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120,2144])],3,10⟩
theorem w2437_empty_4_1_4_1_1 : frontier 4 1 w2437_state_4_1_4_1_1 = [] := by decide +kernel
theorem w2437_closed_4_1_4_1_1 : cutEval 4 w2437_state_4_1_4_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_1_4_1_1]
  rfl
#print axioms w2437_closed_4_1_4_1_1
end ShanDenseSearch
