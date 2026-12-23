import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_2_1 : CutState := ⟨14,[9218,8720,2564,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10248,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,1104,4176]),(false,[608,1120,8288])],2,10⟩
theorem w2437_empty_1_1_1_1_2_1 : frontier 4 5 w2437_state_1_1_1_1_2_1 = [] := by decide +kernel
theorem w2437_closed_1_1_1_1_2_1 : cutEval 4 w2437_state_1_1_1_1_2_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_1_1_1_1_2_1]
  rfl
#print axioms w2437_closed_1_1_1_1_2_1
end ShanDenseSearch
