import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_0_0 : CutState := ⟨14,[9218,8705,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_5_0_4_3_0_0 : frontier 4 3 w2437_state_5_0_4_3_0_0 = [] := by decide +kernel
theorem w2437_closed_5_0_4_3_0_0 : cutEval 4 w2437_state_5_0_4_3_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_0_4_3_0_0]
  rfl
#print axioms w2437_closed_5_0_4_3_0_0
end ShanDenseSearch
