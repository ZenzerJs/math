import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_1_2_1_2 : CutState := ⟨13,[9218,8712,2564,1552,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[546,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,8212]),(false,[164,1060,8228]),(false,[324,8260]),(false,[8272]),(false,[608,1120,8288])],2,10⟩
theorem w2437_empty_1_0_2_1_2_1_2 : frontier 4 1 w2437_state_1_0_2_1_2_1_2 = [] := by decide +kernel
theorem w2437_closed_1_0_2_1_2_1_2 : cutEval 4 w2437_state_1_0_2_1_2_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_2_1_2_1_2]
  rfl
#print axioms w2437_closed_1_0_2_1_2_1_2
end ShanDenseSearch
