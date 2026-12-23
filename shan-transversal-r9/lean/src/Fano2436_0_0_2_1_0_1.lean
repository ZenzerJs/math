import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_1_0_1 : CutState := ⟨13,[9218,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,1060,8228]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem w2436_frontier_0_0_2_1_0_1 : frontier 4 5 w2436_state_0_0_2_1_0_1 = [] := by decide +kernel
theorem w2436_closed_0_0_2_1_0_1 : cutEval 4 w2436_state_0_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_2_1_0_1]
  rfl
#print axioms w2436_closed_0_0_2_1_0_1
end ShanDenseSearch
