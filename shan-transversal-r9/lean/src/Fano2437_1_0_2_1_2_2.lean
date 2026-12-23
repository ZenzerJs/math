import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_1_2_2 : CutState := ⟨14,[9220,8712,2564,1552,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[164,4132]),(false,[196,324,4164]),(false,[8272]),(false,[608,1120,8288])],2,10⟩
theorem w2437_empty_1_0_2_1_2_2 : frontier 4 2 w2437_state_1_0_2_1_2_2 = [] := by decide +kernel
theorem w2437_closed_1_0_2_1_2_2 : cutEval 4 w2437_state_1_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_0_2_1_2_2]
  rfl
#print axioms w2437_closed_1_0_2_1_2_2
end ShanDenseSearch
