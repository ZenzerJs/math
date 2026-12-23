import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_2_3_0_0_3_0 : CutState := ⟨12,[10244,9248,8706,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,1034,2058,4106]),(false,[274]),(false,[2082]),(false,[2114]),(false,[140,524,1036,4108]),(false,[1044]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],0,10⟩
theorem w2437_empty_3_0_2_3_0_0_3_0 : frontier 4 5 w2437_state_3_0_2_3_0_0_3_0 = [] := by decide +kernel
theorem w2437_closed_3_0_2_3_0_0_3_0 : cutEval 4 w2437_state_3_0_2_3_0_0_3_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_0_2_3_0_0_3_0]
  rfl
#print axioms w2437_closed_3_0_2_3_0_0_3_0
end ShanDenseSearch
