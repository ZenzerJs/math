import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_3_0_1 : CutState := ⟨14,[9218,4609,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,8225]),(false,[138,522,2058,4106]),(false,[146,530,4114]),(false,[162,290,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,8212]),(false,[164,292,8228]),(false,[]),(false,[1104,8272]),(false,[224,352,2144,8288])],2,10⟩
theorem w2437_empty_7_0_2_3_0_1 : frontier 4 3 w2437_state_7_0_2_3_0_1 = [] := by decide +kernel
theorem w2437_closed_7_0_2_3_0_1 : cutEval 4 w2437_state_7_0_2_3_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_3_0_1]
  rfl
#print axioms w2437_closed_7_0_2_3_0_1
end ShanDenseSearch
