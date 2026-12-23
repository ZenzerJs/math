import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_3_4_0_3_2_0_1 : CutState := ⟨11,[1041,10242,6152,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,524]),(false,[2068]),(false,[292]),(false,[2116]),(false,[]),(false,[352])],0,9⟩
theorem w2437_empty_6_0_3_4_0_3_2_0_1 : frontier 4 4 w2437_state_6_0_3_4_0_3_2_0_1 = [] := by decide +kernel
theorem w2437_closed_6_0_3_4_0_3_2_0_1 : cutEval 4 w2437_state_6_0_3_4_0_3_2_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_3_4_0_3_2_0_1]
  rfl
#print axioms w2437_closed_6_0_3_4_0_3_2_0_1
end ShanDenseSearch
