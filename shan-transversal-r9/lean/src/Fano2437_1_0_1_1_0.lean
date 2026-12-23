import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_1_0 : CutState := ⟨15,[8705,2564,1544,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],3,10⟩
theorem w2437_empty_1_0_1_1_0 : frontier 4 4 w2437_state_1_0_1_1_0 = [] := by decide +kernel
theorem w2437_closed_1_0_1_1_0 : cutEval 4 w2437_state_1_0_1_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_1_1_0]
  rfl
#print axioms w2437_closed_1_0_1_1_0
end ShanDenseSearch
