import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_2_1 : CutState := ⟨14,[9218,8708,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[]),(false,[324]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_5_0_4_3_2_1 : frontier 4 1 w2437_state_5_0_4_3_2_1 = [] := by decide +kernel
theorem w2437_closed_5_0_4_3_2_1 : cutEval 4 w2437_state_5_0_4_3_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_0_4_3_2_1]
  rfl
#print axioms w2437_closed_5_0_4_3_2_1
end ShanDenseSearch
