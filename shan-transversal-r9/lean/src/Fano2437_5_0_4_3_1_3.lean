import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_1_3 : CutState := ⟨14,[9232,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10244,10248]),(false,[145,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274]),(false,[]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[8260]),(false,[208,336]),(false,[608])],2,10⟩
theorem w2437_empty_5_0_4_3_1_3 : frontier 4 1 w2437_state_5_0_4_3_1_3 = [] := by decide +kernel
theorem w2437_closed_5_0_4_3_1_3 : cutEval 4 w2437_state_5_0_4_3_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_0_4_3_1_3]
  rfl
#print axioms w2437_closed_5_0_4_3_1_3
end ShanDenseSearch
