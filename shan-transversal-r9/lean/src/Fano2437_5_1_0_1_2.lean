import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_0_1_2 : CutState := ⟨15,[8720,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6152,6160,6176]),(true,[10248,10272]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_5_1_0_1_2 : frontier 4 4 w2437_state_5_1_0_1_2 = [] := by decide +kernel
theorem w2437_closed_5_1_0_1_2 : cutEval 4 w2437_state_5_1_0_1_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_0_1_2]
  rfl
#print axioms w2437_closed_5_1_0_1_2
end ShanDenseSearch
