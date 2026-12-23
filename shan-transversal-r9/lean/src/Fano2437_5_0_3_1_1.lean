import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_1_1 : CutState := ⟨15,[8706,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6152,6160,6176]),(true,[10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_5_0_3_1_1 : frontier 4 4 w2437_state_5_0_3_1_1 = [] := by decide +kernel
theorem w2437_closed_5_0_3_1_1 : cutEval 4 w2437_state_5_0_3_1_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_3_1_1]
  rfl
#print axioms w2437_closed_5_0_3_1_1
end ShanDenseSearch
