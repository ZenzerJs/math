import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_4_0_2_1_0_3 : CutState := ⟨11,[10242,6152,9220,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530]),(false,[162,290,1058]),(false,[]),(false,[140,524]),(false,[2068]),(false,[292]),(false,[2116]),(false,[2128]),(false,[224,352])],0,10⟩
theorem w2437_empty_6_0_2_4_0_2_1_0_3 : frontier 4 4 w2437_state_6_0_2_4_0_2_1_0_3 = [] := by decide +kernel
theorem w2437_closed_6_0_2_4_0_2_1_0_3 : cutEval 4 w2437_state_6_0_2_4_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_2_4_0_2_1_0_3]
  rfl
#print axioms w2437_closed_6_0_2_4_0_2_1_0_3
end ShanDenseSearch
