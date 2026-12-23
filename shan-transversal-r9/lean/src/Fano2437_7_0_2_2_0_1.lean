import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_2_0_1 : CutState := ⟨14,[9218,4609,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10256,10272]),(false,[145,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[146,274,2066,4114]),(false,[162,546,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,8212]),(false,[164,548,1060,8228]),(false,[]),(false,[208,336,2128,8272]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_7_0_2_2_0_1 : frontier 4 3 w2437_state_7_0_2_2_0_1 = [] := by decide +kernel
theorem w2437_closed_7_0_2_2_0_1 : cutEval 4 w2437_state_7_0_2_2_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_2_0_1]
  rfl
#print axioms w2437_closed_7_0_2_2_0_1
end ShanDenseSearch
