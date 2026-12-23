import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_2_0_1 : CutState := ⟨13,[6160,9217,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[146,1042]),(false,[546]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044]),(false,[]),(false,[196,324,8260]),(false,[208,336,1104]),(false,[])],1,10⟩
theorem w2437_empty_2_0_2_2_2_0_1 : frontier 4 1 w2437_state_2_0_2_2_2_0_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_2_0_1 : cutEval 4 w2437_state_2_0_2_2_2_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_2_2_2_0_1]
  rfl
#print axioms w2437_closed_2_0_2_2_2_0_1
end ShanDenseSearch
