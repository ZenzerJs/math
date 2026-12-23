import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_2_1_2 : CutState := ⟨14,[9232,8706,2576,1544,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10244,10248,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,274,4114]),(false,[]),(false,[194,322,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[548]),(false,[8260]),(false,[208,4176]),(false,[608])],2,10⟩
theorem w2437_empty_1_0_1_2_1_2 : frontier 4 1 w2437_state_1_0_1_2_1_2 = [] := by decide +kernel
theorem w2437_closed_1_0_1_2_1_2 : cutEval 4 w2437_state_1_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_1_2_1_2]
  rfl
#print axioms w2437_closed_1_0_1_2_1_2
end ShanDenseSearch
