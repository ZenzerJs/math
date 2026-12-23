import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_4_0_2_1 : CutState := ⟨14,[9218,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[]),(false,[1104,8272]),(false,[608,1120])],2,10⟩
theorem w2437_empty_2_0_4_0_2_1 : frontier 4 3 w2437_state_2_0_4_0_2_1 = [] := by decide +kernel
theorem w2437_closed_2_0_4_0_2_1 : cutEval 4 w2437_state_2_0_4_0_2_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_2_0_4_0_2_1]
  rfl
#print axioms w2437_closed_2_0_4_0_2_1
end ShanDenseSearch
