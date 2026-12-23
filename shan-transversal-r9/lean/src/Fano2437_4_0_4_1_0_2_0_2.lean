import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_1_0_2_0_2 : CutState := ⟨12,[6176,9217,8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[1060]),(false,[196]),(false,[208,336,2128]),(false,[608,1120])],0,10⟩
theorem w2437_empty_4_0_4_1_0_2_0_2 : frontier 4 4 w2437_state_4_0_4_1_0_2_0_2 = [] := by decide +kernel
theorem w2437_closed_4_0_4_1_0_2_0_2 : cutEval 4 w2437_state_4_0_4_1_0_2_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_4_0_4_1_0_2_0_2]
  rfl
#print axioms w2437_closed_4_0_4_1_0_2_0_2
end ShanDenseSearch
