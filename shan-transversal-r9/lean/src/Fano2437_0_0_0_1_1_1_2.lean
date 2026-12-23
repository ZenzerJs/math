import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_0_1_1_1_2 : CutState := ⟨13,[6176,8720,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,1034,2058]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,2128,4176]),(false,[608,1120])],1,10⟩
theorem w2437_empty_0_0_0_1_1_1_2 : frontier 4 5 w2437_state_0_0_0_1_1_1_2 = [] := by decide +kernel
theorem w2437_closed_0_0_0_1_1_1_2 : cutEval 4 w2437_state_0_0_0_1_1_1_2 = false := by
  rw [← frontier_correct 4 5,w2437_empty_0_0_0_1_1_1_2]
  rfl
#print axioms w2437_closed_0_0_0_1_1_1_2
end ShanDenseSearch
