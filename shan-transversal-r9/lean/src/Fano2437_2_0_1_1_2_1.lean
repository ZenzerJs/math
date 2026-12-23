import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_1_1_2_1 : CutState := ⟨14,[9218,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[1044]),(false,[548,1060]),(false,[]),(false,[1104,2128,4176]),(false,[608,1120])],2,10⟩
theorem w2437_empty_2_0_1_1_2_1 : frontier 4 2 w2437_state_2_0_1_1_2_1 = [] := by decide +kernel
theorem w2437_closed_2_0_1_1_2_1 : cutEval 4 w2437_state_2_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_1_1_2_1]
  rfl
#print axioms w2437_closed_2_0_1_1_2_1
end ShanDenseSearch
