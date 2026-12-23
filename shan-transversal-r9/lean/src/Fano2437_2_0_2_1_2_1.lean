import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_2_1 : CutState := ⟨14,[9218,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,2066]),(false,[]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[148,1044]),(false,[548,1060]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_2_0_2_1_2_1 : frontier 4 2 w2437_state_2_0_2_1_2_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_1_2_1 : cutEval 4 w2437_state_2_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_2_1_2_1]
  rfl
#print axioms w2437_closed_2_0_2_1_2_1
end ShanDenseSearch
