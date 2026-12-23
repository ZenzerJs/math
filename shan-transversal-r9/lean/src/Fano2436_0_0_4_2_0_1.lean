import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_4_2_0_1 : CutState := ⟨13,[9218,4609,1552,8480,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[162,546,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[164,548,1060]),(false,[]),(false,[208,336,2128,8272]),(false,[224,608,1120,4192])],1,11⟩
theorem w2436_frontier_0_0_4_2_0_1 : frontier 4 1 w2436_state_0_0_4_2_0_1 = [] := by decide +kernel
theorem w2436_closed_0_0_4_2_0_1 : cutEval 4 w2436_state_0_0_4_2_0_1 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_4_2_0_1]
  rfl
#print axioms w2436_closed_0_0_4_2_0_1
end ShanDenseSearch
