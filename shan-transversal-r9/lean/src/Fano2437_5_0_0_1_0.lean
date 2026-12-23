import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_1_0 : CutState := ⟨15,[8705,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,10⟩
theorem w2437_empty_5_0_0_1_0 : frontier 4 4 w2437_state_5_0_0_1_0 = [] := by decide +kernel
theorem w2437_closed_5_0_0_1_0 : cutEval 4 w2437_state_5_0_0_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_0_1_0]
  rfl
#print axioms w2437_closed_5_0_0_1_0
end ShanDenseSearch
