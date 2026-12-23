import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_1_2_4 : CutState := ⟨14,[8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_5_0_0_1_2_4 : frontier 4 1 w2437_state_5_0_0_1_2_4 = [] := by decide +kernel
theorem w2437_closed_5_0_0_1_2_4 : cutEval 4 w2437_state_5_0_0_1_2_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_0_0_1_2_4]
  rfl
#print axioms w2437_closed_5_0_0_1_2_4
end ShanDenseSearch
