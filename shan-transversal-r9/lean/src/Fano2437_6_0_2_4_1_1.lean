import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_4_1_1 : CutState := ⟨14,[9218,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,2058]),(false,[2066]),(false,[162,290]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,1060]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_6_0_2_4_1_1 : frontier 4 7 w2437_state_6_0_2_4_1_1 = [] := by decide +kernel
theorem w2437_closed_6_0_2_4_1_1 : cutEval 4 w2437_state_6_0_2_4_1_1 = false := by
  rw [← frontier_correct 4 7,w2437_empty_6_0_2_4_1_1]
  rfl
#print axioms w2437_closed_6_0_2_4_1_1
end ShanDenseSearch
