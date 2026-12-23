import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_0_2_0 : CutState := ⟨14,[4610,1552,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[6152,6160]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,2066]),(false,[162,1058]),(false,[194,2114]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148]),(false,[1060]),(false,[]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],2,11⟩
theorem w2436_frontier_0_0_0_2_0 : frontier 4 5 w2436_state_0_0_0_2_0 = [] := by decide +kernel
theorem w2436_closed_0_0_0_2_0 : cutEval 4 w2436_state_0_0_0_2_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_0_2_0]
  rfl
#print axioms w2436_closed_0_0_0_2_0
end ShanDenseSearch
