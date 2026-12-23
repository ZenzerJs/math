import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_2_0_2_1 : CutState := ⟨12,[10244,6176,9217,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[]),(false,[]),(false,[140,1036]),(false,[148,276]),(false,[1060]),(false,[196,324]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem w2437_empty_2_0_2_2_2_0_2_1 : frontier 4 1 w2437_state_2_0_2_2_2_0_2_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_2_0_2_1 : cutEval 4 w2437_state_2_0_2_2_2_0_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_2_2_2_0_2_1]
  rfl
#print axioms w2437_closed_2_0_2_2_2_0_2_1
end ShanDenseSearch
