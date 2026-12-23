import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_2_4_0_0_2_0 : CutState := ⟨12,[10244,9232,8706,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,1034,2058,4106]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,524,1036,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],0,10⟩
theorem w2437_empty_3_0_2_4_0_0_2_0 : frontier 4 5 w2437_state_3_0_2_4_0_0_2_0 = [] := by decide +kernel
theorem w2437_closed_3_0_2_4_0_0_2_0 : cutEval 4 w2437_state_3_0_2_4_0_0_2_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_0_2_4_0_0_2_0]
  rfl
#print axioms w2437_closed_3_0_2_4_0_0_2_0
end ShanDenseSearch
