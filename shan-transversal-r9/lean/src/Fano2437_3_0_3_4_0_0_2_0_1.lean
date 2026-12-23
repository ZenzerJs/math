import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_3_4_0_0_2_0_1 : CutState := ⟨11,[1041,10244,9224,8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,2058]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,524,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],0,9⟩
theorem w2437_empty_3_0_3_4_0_0_2_0_1 : frontier 4 4 w2437_state_3_0_3_4_0_0_2_0_1 = [] := by decide +kernel
theorem w2437_closed_3_0_3_4_0_0_2_0_1 : cutEval 4 w2437_state_3_0_3_4_0_0_2_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_3_0_3_4_0_0_2_0_1]
  rfl
#print axioms w2437_closed_3_0_3_4_0_0_2_0_1
end ShanDenseSearch
