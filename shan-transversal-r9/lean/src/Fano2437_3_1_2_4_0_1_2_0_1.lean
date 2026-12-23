import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_2_4_0_1_2_0_1 : CutState := ⟨11,[273,10241,9232,8708,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116]),(false,[2128]),(false,[352,1120,8288])],0,9⟩
theorem w2437_empty_3_1_2_4_0_1_2_0_1 : frontier 4 3 w2437_state_3_1_2_4_0_1_2_0_1 = [] := by decide +kernel
theorem w2437_closed_3_1_2_4_0_1_2_0_1 : cutEval 4 w2437_state_3_1_2_4_0_1_2_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_1_2_4_0_1_2_0_1]
  rfl
#print axioms w2437_closed_3_1_2_4_0_1_2_0_1
end ShanDenseSearch
