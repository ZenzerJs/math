import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_3_4_0_0_2_0_2 : CutState := ⟨11,[10244,9224,8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,268,524,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],0,10⟩
theorem w2437_empty_3_0_3_4_0_0_2_0_2 : frontier 4 3 w2437_state_3_0_3_4_0_0_2_0_2 = [] := by decide +kernel
theorem w2437_closed_3_0_3_4_0_0_2_0_2 : cutEval 4 w2437_state_3_0_3_4_0_0_2_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_0_3_4_0_0_2_0_2]
  rfl
#print axioms w2437_closed_3_0_3_4_0_0_2_0_2
end ShanDenseSearch
